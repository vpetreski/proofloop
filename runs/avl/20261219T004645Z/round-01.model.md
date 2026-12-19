```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌<◌, ◌≤◌, max
from native.Bool use
    eqb, leb, ltb, leb-eq-true_iff, leb-eq-false_iff, ltb-eq-true_iff, ltb-eq-false_iff, eqb-eq-true_iff
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌∷◌, ◌++◌
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌
from challenge.Spec use Contract, Tree, leaf, node, height, Balanced, keys, Ascending, member

-- ---- splitting on a test
split : {A : Type 0} (P : A → Type 0) (b : Bool) (x y : A) →
    (b ≡ true → P x) → (b ≡ false → P y) → P (cond b x y)
split P true x y f g = f refl
split P false x y f g = g refl

tri : (a b : ℕ) → (a < b) ⊎ ((a ≡ b) ⊎ (b < a))
tri a b = go (ltb a b) refl (ltb b a) refl
  where
    go : (p : Bool) → ltb a b ≡ p → (q : Bool) → ltb b a ≡ q → (a < b) ⊎ ((a ≡ b) ⊎ (b < a))
    go true e q e2 = inl ((ltb-eq-true_iff a b).0 e)
    go false e true e2 = inr (inr ((ltb-eq-true_iff b a).0 e2))
    go false e false e2 = inr (inl (omega ((ltb-eq-false_iff a b).0 e, (ltb-eq-false_iff b a).0 e2)))

by-tri : {C : Type 0} (a b : ℕ) → (a < b → C) → (a ≡ b → C) → (b < a → C) → C
by-tri a b f g h = elim (tri a b) [ inl p ↦ f p | inr s ↦ elim s [ inl p2 ↦ g p2 | inr p3 ↦ h p3 ] ]

le-or : (a b : ℕ) → (a ≤ b) ⊎ (b < a)
le-or a b = go (leb a b) refl
  where
    go : (p : Bool) → leb a b ≡ p → (a ≤ b) ⊎ (b < a)
    go true e = inl ((leb-eq-true_iff a b).0 e)
    go false e = inr ((leb-eq-false_iff a b).0 e)

-- ---- the tree
abbrev mk : Tree → ℕ → Tree → Tree
mk l x r = node (suc (max (height l) (height r))) l x r

dblR : Tree → ℕ → Tree → ℕ → Tree → Tree
dblR ll lx leaf x r = mk ll lx (mk leaf x r)
dblR ll lx (node h a y b) x r = mk (mk ll lx a) y (mk b x r)

rotR : Tree → ℕ → Tree → Tree
rotR leaf x r = mk leaf x r
rotR (node h ll lx lr) x r =
    cond (leb (height lr) (height ll)) (mk ll lx (mk lr x r)) (dblR ll lx lr x r)

dblL : Tree → ℕ → Tree → ℕ → Tree → Tree
dblL l x leaf rx rr = mk (mk l x leaf) rx rr
dblL l x (node h a y b) rx rr = mk (mk l x a) y (mk b rx rr)

rotL : Tree → ℕ → Tree → Tree
rotL l x leaf = mk l x leaf
rotL l x (node h rl rx rr) =
    cond (leb (height rl) (height rr)) (mk (mk l x rl) rx rr) (dblL l x rl rx rr)

bal : Tree → ℕ → Tree → Tree
bal l x r =
    cond (ltb (suc (height r)) (height l)) (rotR l x r)
      (cond (ltb (suc (height l)) (height r)) (rotL l x r) (mk l x r))

avl-insert : ℕ → Tree → Tree
avl-insert k leaf = node 1 leaf k leaf
avl-insert k (node h l x r) =
    cond (ltb k x) (bal (avl-insert k l) x r)
      (cond (ltb x k) (bal l x (avl-insert k r)) (node h l x r))

-- ---- keys
app-assoc : (a b c : List ℕ) → (a ++ b) ++ c ≡ a ++ (b ++ c)
app-assoc [] b c = refl
app-assoc (x ∷ a) b c = ap (λ (t : List ℕ). x ∷ t) (app-assoc a b c)

keys-dblR : (ll : Tree) (lx : ℕ) (lr : Tree) (x : ℕ) (r : Tree) →
    keys (dblR ll lx lr x r) ≡ (keys ll ++ (lx ∷ keys lr)) ++ (x ∷ keys r)
unfolding dblR
keys-dblR ll lx leaf x r = sym (app-assoc (keys ll) (lx ∷ []) (x ∷ keys r))
keys-dblR ll lx (node h a y b) x r =
    app-assoc (keys ll) (lx ∷ keys a) (y ∷ (keys b ++ (x ∷ keys r)))
      ∙ ap (λ (t : List ℕ). keys ll ++ (lx ∷ t)) (sym (app-assoc (keys a) (y ∷ keys b) (x ∷ keys r)))
      ∙ sym (app-assoc (keys ll) (lx ∷ (keys a ++ (y ∷ keys b))) (x ∷ keys r))

keys-rotR : (l : Tree) (x : ℕ) (r : Tree) → keys (rotR l x r) ≡ keys l ++ (x ∷ keys r)
unfolding rotR
keys-rotR leaf x r = refl
keys-rotR (node h ll lx lr) x r =
    split (λ (t : Tree). keys t ≡ (keys ll ++ (lx ∷ keys lr)) ++ (x ∷ keys r))
      (leb (height lr) (height ll)) (mk ll lx (mk lr x r)) (dblR ll lx lr x r)
      (λ c. sym (app-assoc (keys ll) (lx ∷ keys lr) (x ∷ keys r)))
      (λ c. keys-dblR ll lx lr x r)

keys-dblL : (l : Tree) (x : ℕ) (rl : Tree) (rx : ℕ) (rr : Tree) →
    keys (dblL l x rl rx rr) ≡ keys l ++ (x ∷ (keys rl ++ (rx ∷ keys rr)))
unfolding dblL
keys-dblL l x leaf rx rr = app-assoc (keys l) (x ∷ []) (rx ∷ keys rr)
keys-dblL l x (node h a y b) rx rr =
    app-assoc (keys l) (x ∷ keys a) (y ∷ (keys b ++ (rx ∷ keys rr)))
      ∙ ap (λ (t : List ℕ). keys l ++ (x ∷ t)) (sym (app-assoc (keys a) (y ∷ keys b) (rx ∷ keys rr)))

keys-rotL : (l : Tree) (x : ℕ) (r : Tree) → keys (rotL l x r) ≡ keys l ++ (x ∷ keys r)
unfolding rotL
keys-rotL l x leaf = refl
keys-rotL l x (node h rl rx rr) =
    split (λ (t : Tree). keys t ≡ keys l ++ (x ∷ (keys rl ++ (rx ∷ keys rr))))
      (leb (height rl) (height rr)) (mk (mk l x rl) rx rr) (dblL l x rl rx rr)
      (λ c. app-assoc (keys l) (x ∷ keys rl) (rx ∷ keys rr))
      (λ c. keys-dblL l x rl rx rr)

keys-bal : (l : Tree) (x : ℕ) (r : Tree) → keys (bal l x r) ≡ keys l ++ (x ∷ keys r)
unfolding bal
keys-bal l x r =
    split (λ (t : Tree). keys t ≡ keys l ++ (x ∷ keys r)) (ltb (suc (height r)) (height l)) (rotR l x r)
      (cond (ltb (suc (height l)) (height r)) (rotL l x r) (mk l x r))
      (λ c. keys-rotR l x r)
      (λ c. split (λ (t : Tree). keys t ≡ keys l ++ (x ∷ keys r))
          (ltb (suc (height l)) (height r)) (rotL l x r) (mk l x r)
          (λ c2. keys-rotL l x r) (λ c2. refl))

-- ---- members
or-assoc : (p q r : Bool) → cond p true (cond q true r) ≡ cond (cond p true q) true r
or-assoc true q r = refl
or-assoc false q r = refl

or-swap : (p q r : Bool) → cond p true (cond q true r) ≡ cond q true (cond p true r)
or-swap true true r = refl
or-swap true false r = refl
or-swap false q r = refl

or-true : (p q : Bool) → q ≡ true → cond p true q ≡ true
or-true true q e = refl
or-true false q e = e

absorb : (p q : Bool) → (p ≡ true → q ≡ true) → q ≡ cond p true q
absorb true q f = f refl
absorb false q f = refl

member-app : (x : ℕ) (a b : List ℕ) → member x (a ++ b) ≡ cond (member x a) true (member x b)
member-app x [] b = refl
member-app x (y ∷ a) b =
    ap (λ (t : Bool). cond (eqb x y) true t) (member-app x a b)
      ∙ or-assoc (eqb x y) (member x a) (member x b)

member-in : (x : ℕ) (a b : List ℕ) → member x (a ++ (x ∷ b)) ≡ true
member-in x a b =
    member-app x a (x ∷ b)
      ∙ or-true (member x a) (cond (eqb x x) true (member x b))
          (ap (λ (c : Bool). cond c true (member x b)) ((eqb-eq-true_iff x x).1 refl))

members-ok : (k x : ℕ) (t : Tree) →
    member x (keys (avl-insert k t)) ≡ cond (eqb x k) true (member x (keys t))
unfolding avl-insert
members-ok k x leaf = refl
members-ok k x (node h l y r) =
    split (λ (t : Tree). member x (keys t) ≡ cond (eqb x k) true (member x (keys l ++ (y ∷ keys r))))
      (ltb k y) (bal (avl-insert k l) y r)
      (cond (ltb y k) (bal l y (avl-insert k r)) (node h l y r))
      (λ c. ap (λ (s : List ℕ). member x s) (keys-bal (avl-insert k l) y r)
          ∙ member-app x (keys (avl-insert k l)) (y ∷ keys r)
          ∙ ap (λ (bb : Bool). cond bb true (member x (y ∷ keys r))) (members-ok k x l)
          ∙ sym (or-assoc (eqb x k) (member x (keys l)) (member x (y ∷ keys r)))
          ∙ ap (λ (bb : Bool). cond (eqb x k) true bb) (sym (member-app x (keys l) (y ∷ keys r))))
      (λ c. split (λ (t : Tree). member x (keys t) ≡ cond (eqb x k) true (member x (keys l ++ (y ∷ keys r))))
          (ltb y k) (bal l y (avl-insert k r)) (node h l y r)
          (λ c2. ap (λ (s : List ℕ). member x s) (keys-bal l y (avl-insert k r))
              ∙ member-app x (keys l) (y ∷ keys (avl-insert k r))
              ∙ ap (λ (bb : Bool). cond (member x (keys l)) true (cond (eqb x y) true bb)) (members-ok k x r)
              ∙ ap (λ (bb : Bool). cond (member x (keys l)) true bb)
                  (or-swap (eqb x y) (eqb x k) (member x (keys r)))
              ∙ or-swap (member x (keys l)) (eqb x k) (cond (eqb x y) true (member x (keys r)))
              ∙ ap (λ (bb : Bool). cond (eqb x k) true bb) (sym (member-app x (keys l) (y ∷ keys r))))
          (λ c2. absorb (eqb x k) (member x (keys l ++ (y ∷ keys r)))
              (λ e. let pxk : x ≡ k = (eqb-eq-true_iff x k).0 e in
                  let pky : k ≡ y = omega ((ltb-eq-false_iff k y).0 c, (ltb-eq-false_iff y k).0 c2) in
                  subst (λ (z : ℕ). member z (keys l ++ (y ∷ keys r)) ≡ true) (sym (pxk ∙ pky))
                    (member-in y (keys l) (keys r)))))

-- ---- order, through insertion into a sorted list
ins : ℕ → List ℕ → List ℕ
ins k [] = k ∷ []
ins k (y ∷ ys) = cond (ltb k y) (k ∷ (y ∷ ys)) (cond (ltb y k) (y ∷ ins k ys) (y ∷ ys))

ins-lt : (k y : ℕ) (ys : List ℕ) → k < y → ins k (y ∷ ys) ≡ k ∷ (y ∷ ys)
unfolding ins
ins-lt k y ys h =
    ap (λ (c : Bool). cond c (k ∷ (y ∷ ys)) (cond (ltb y k) (y ∷ ins k ys) (y ∷ ys)))
      ((ltb-eq-true_iff k y).1 h)

ins-gt : (k y : ℕ) (ys : List ℕ) → y < k → ins k (y ∷ ys) ≡ y ∷ ins k ys
unfolding ins
ins-gt k y ys h =
    ap (λ (c : Bool). cond c (k ∷ (y ∷ ys)) (cond (ltb y k) (y ∷ ins k ys) (y ∷ ys)))
      ((ltb-eq-false_iff k y).1 omega)
      ∙ ap (λ (c : Bool). cond c (y ∷ ins k ys) (y ∷ ys)) ((ltb-eq-true_iff y k).1 h)

ins-eq : (k y : ℕ) (ys : List ℕ) → k ≡ y → ins k (y ∷ ys) ≡ y ∷ ys
unfolding ins
ins-eq k y ys e =
    ap (λ (c : Bool). cond c (k ∷ (y ∷ ys)) (cond (ltb y k) (y ∷ ins k ys) (y ∷ ys)))
      ((ltb-eq-false_iff k y).1 omega)
      ∙ ap (λ (c : Bool). cond c (y ∷ ins k ys) (y ∷ ys)) ((ltb-eq-false_iff y k).1 omega)

asc-tail : (x : ℕ) (xs : List ℕ) → Ascending (x ∷ xs) → Ascending xs
asc-tail x [] h = tt
asc-tail x (y ∷ ys) h = h.1

asc-ins : (lo k : ℕ) (xs : List ℕ) → lo < k → Ascending (lo ∷ xs) → Ascending (lo ∷ ins k xs)
unfolding ins
asc-ins lo k [] h a = (h, tt)
asc-ins lo k (y ∷ ys) h a =
    by-tri k y
      (λ p. subst (λ (l : List ℕ). Ascending (lo ∷ l)) (sym (ins-lt k y ys p)) (h, (p, a.1)))
      (λ p. subst (λ (l : List ℕ). Ascending (lo ∷ l)) (sym (ins-eq k y ys p)) a)
      (λ p. subst (λ (l : List ℕ). Ascending (lo ∷ l)) (sym (ins-gt k y ys p)) (a.0, asc-ins y k ys p a.1))

asc-ins-top : (k : ℕ) (xs : List ℕ) → Ascending xs → Ascending (ins k xs)
unfolding ins
asc-ins-top k [] a = tt
asc-ins-top k (y ∷ ys) a =
    by-tri k y
      (λ p. subst Ascending (sym (ins-lt k y ys p)) (p, a))
      (λ p. subst Ascending (sym (ins-eq k y ys p)) a)
      (λ p. subst Ascending (sym (ins-gt k y ys p)) (asc-ins y k ys p a))

asc-app-l : (xs : List ℕ) (y : ℕ) (zs : List ℕ) → Ascending (xs ++ (y ∷ zs)) → Ascending xs
asc-app-l [] y zs h = tt
asc-app-l (a ∷ []) y zs h = tt
asc-app-l (a ∷ (b ∷ bs)) y zs h = (h.0, asc-app-l (b ∷ bs) y zs h.1)

asc-app-r : (xs : List ℕ) (y : ℕ) (zs : List ℕ) → Ascending (xs ++ (y ∷ zs)) → Ascending (y ∷ zs)
asc-app-r [] y zs h = h
asc-app-r (a ∷ as) y zs h = asc-app-r as y zs (asc-tail a (as ++ (y ∷ zs)) h)

asc-lt : (a : ℕ) (as : List ℕ) (y : ℕ) (zs : List ℕ) → Ascending (a ∷ (as ++ (y ∷ zs))) → a < y
asc-lt a [] y zs h = h.0
asc-lt a (b ∷ bs) y zs h = omega (h.0, asc-lt b bs y zs h.1)

ins-left : (k y : ℕ) (xs zs : List ℕ) → k < y → Ascending (xs ++ (y ∷ zs)) →
    ins k (xs ++ (y ∷ zs)) ≡ ins k xs ++ (y ∷ zs)
unfolding ins
ins-left k y [] zs h a = ins-lt k y zs h
ins-left k y (b ∷ bs) zs h a =
    by-tri k b
      (λ p. ins-lt k b (bs ++ (y ∷ zs)) p ∙ sym (ap (λ (l : List ℕ). l ++ (y ∷ zs)) (ins-lt k b bs p)))
      (λ p. ins-eq k b (bs ++ (y ∷ zs)) p ∙ sym (ap (λ (l : List ℕ). l ++ (y ∷ zs)) (ins-eq k b bs p)))
      (λ p. ins-gt k b (bs ++ (y ∷ zs)) p
          ∙ ap (λ (l : List ℕ). b ∷ l) (ins-left k y bs zs h (asc-tail b (bs ++ (y ∷ zs)) a))
          ∙ sym (ap (λ (l : List ℕ). l ++ (y ∷ zs)) (ins-gt k b bs p)))

ins-right : (k y : ℕ) (xs zs : List ℕ) → y < k → Ascending (xs ++ (y ∷ zs)) →
    ins k (xs ++ (y ∷ zs)) ≡ xs ++ (y ∷ ins k zs)
ins-right k y [] zs h a = ins-gt k y zs h
ins-right k y (b ∷ bs) zs h a =
    ins-gt k b (bs ++ (y ∷ zs)) (omega (asc-lt b bs y zs a, h))
      ∙ ap (λ (l : List ℕ). b ∷ l) (ins-right k y bs zs h (asc-tail b (bs ++ (y ∷ zs)) a))

ins-mid : (k y : ℕ) (xs zs : List ℕ) → k ≡ y → Ascending (xs ++ (y ∷ zs)) →
    ins k (xs ++ (y ∷ zs)) ≡ xs ++ (y ∷ zs)
ins-mid k y [] zs e a = ins-eq k y zs e
ins-mid k y (b ∷ bs) zs e a =
    ins-gt k b (bs ++ (y ∷ zs)) (omega (asc-lt b bs y zs a, e))
      ∙ ap (λ (l : List ℕ). b ∷ l) (ins-mid k y bs zs e (asc-tail b (bs ++ (y ∷ zs)) a))

keys-insert : (k : ℕ) (t : Tree) → Ascending (keys t) → keys (avl-insert k t) ≡ ins k (keys t)
unfolding avl-insert ins
keys-insert k leaf a = refl
keys-insert k (node h l y r) a =
    split (λ (t : Tree). keys t ≡ ins k (keys l ++ (y ∷ keys r)))
      (ltb k y) (bal (avl-insert k l) y r)
      (cond (ltb y k) (bal l y (avl-insert k r)) (node h l y r))
      (λ c. keys-bal (avl-insert k l) y r
          ∙ ap (λ (m : List ℕ). m ++ (y ∷ keys r)) (keys-insert k l (asc-app-l (keys l) y (keys r) a))
          ∙ sym (ins-left k y (keys l) (keys r) ((ltb-eq-true_iff k y).0 c) a))
      (λ c. split (λ (t : Tree). keys t ≡ ins k (keys l ++ (y ∷ keys r)))
          (ltb y k) (bal l y (avl-insert k r)) (node h l y r)
          (λ c2. keys-bal l y (avl-insert k r)
              ∙ ap (λ (m : List ℕ). keys l ++ (y ∷ m))
                  (keys-insert k r (asc-tail y (keys r) (asc-app-r (keys l) y (keys r) a)))
              ∙ sym (ins-right k y (keys l) (keys r) ((ltb-eq-true_iff y k).0 c2) a))
          (λ c2. sym (ins-mid k y (keys l) (keys r)
              (omega ((ltb-eq-false_iff k y).0 c, (ltb-eq-false_iff y k).0 c2)) a)))

ordered-ok : (k : ℕ) (t : Tree) → Ascending (keys t) → Ascending (keys (avl-insert k t))
ordered-ok k t a = subst Ascending (sym (keys-insert k t a)) (asc-ins-top k (keys t) a)

-- ---- balance
abbrev BalOk : Tree → ℕ → ℕ → Type 0
BalOk t hl hr =
    Balanced t × (max hl hr ≤ height t) × (height t ≤ suc (max hl hr))
      × (hl ≤ suc hr → hr ≤ suc hl → height t ≡ suc (max hl hr))

dblR-ok : (ll : Tree) (lx : ℕ) (lr : Tree) (x : ℕ) (r : Tree) →
    Balanced ll → Balanced lr → Balanced r → height ll < height lr →
    max (height ll) (height lr) ≡ suc (height r) → height ll ≤ suc (height lr) → height lr ≤ suc (height ll) →
    Balanced (dblR ll lx lr x r) × (suc (suc (height r)) ≤ height (dblR ll lx lr x r))
      × (height (dblR ll lx lr x r) ≤ suc (suc (suc (height r))))
unfolding dblR
dblR-ok ll lx leaf x r bll blr br p q u v = absurd omega
dblR-ok ll lx (node h a y b) x r bll blr br p q u v =
    ((refl, omega, omega, (refl, omega, omega, bll, blr.3), (refl, omega, omega, blr.4, br)), omega, omega)

rotR-ok : (l : Tree) (x : ℕ) (r : Tree) → Balanced l → Balanced r → height l ≡ suc (suc (height r)) →
    Balanced (rotR l x r) × (suc (suc (height r)) ≤ height (rotR l x r))
      × (height (rotR l x r) ≤ suc (suc (suc (height r))))
unfolding rotR
rotR-ok leaf x r bl br e = absurd omega
rotR-ok (node h ll lx lr) x r bl br e =
    split (λ (t : Tree). Balanced t × (suc (suc (height r)) ≤ height t) × (height t ≤ suc (suc (suc (height r)))))
      (leb (height lr) (height ll)) (mk ll lx (mk lr x r)) (dblR ll lx lr x r)
      (λ c. let s : height lr ≤ height ll = (leb-eq-true_iff (height lr) (height ll)).0 c in
          ((refl, omega (s), omega (s), bl.3, (refl, omega (s), omega (s), bl.4, br)), omega (s), omega (s)))
      (λ c. let s : height ll < height lr = (leb-eq-false_iff (height lr) (height ll)).0 c in
          dblR-ok ll lx lr x r bl.3 bl.4 br s (omega (s)) bl.1 bl.2)

dblL-ok : (l : Tree) (x : ℕ) (rl : Tree) (rx : ℕ) (rr : Tree) →
    Balanced l → Balanced rl → Balanced rr → height rr < height rl →
    max (height rl) (height rr) ≡ suc (height l) → height rl ≤ suc (height rr) → height rr ≤ suc (height rl) →
    Balanced (dblL l x rl rx rr) × (suc (suc (height l)) ≤ height (dblL l x rl rx rr))
      × (height (dblL l x rl rx rr) ≤ suc (suc (suc (height l))))
unfolding dblL
dblL-ok l x leaf rx rr bl brl brr p q u v = absurd omega
dblL-ok l x (node h a y b) rx rr bl brl brr p q u v =
    ((refl, omega, omega, (refl, omega, omega, bl, brl.3), (refl, omega, omega, brl.4, brr)), omega, omega)

rotL-ok : (l : Tree) (x : ℕ) (r : Tree) → Balanced l → Balanced r → height r ≡ suc (suc (height l)) →
    Balanced (rotL l x r) × (suc (suc (height l)) ≤ height (rotL l x r))
      × (height (rotL l x r) ≤ suc (suc (suc (height l))))
unfolding rotL
rotL-ok l x leaf bl br e = absurd omega
rotL-ok l x (node h rl rx rr) bl br e =
    split (λ (t : Tree). Balanced t × (suc (suc (height l)) ≤ height t) × (height t ≤ suc (suc (suc (height l)))))
      (leb (height rl) (height rr)) (mk (mk l x rl) rx rr) (dblL l x rl rx rr)
      (λ c. let s : height rl ≤ height rr = (leb-eq-true_iff (height rl) (height rr)).0 c in
          ((refl, omega (s), omega (s), (refl, omega (s), omega (s), bl, br.3), br.4), omega (s), omega (s)))
      (λ c. let s : height rr < height rl = (leb-eq-false_iff (height rl) (height rr)).0 c in
          dblL-ok l x rl rx rr bl br.3 br.4 s (omega (s)) br.1 br.2)

bal-ok : (l : Tree) (x : ℕ) (r : Tree) → Balanced l → Balanced r →
    height l ≤ suc (suc (height r)) → height r ≤ suc (suc (height l)) → BalOk (bal l x r) (height l) (height r)
unfolding bal
bal-ok l x r bl br u v =
    split (λ (t : Tree). BalOk t (height l) (height r))
      (ltb (suc (height r)) (height l)) (rotR l x r)
      (cond (ltb (suc (height l)) (height r)) (rotL l x r) (mk l x r))
      (λ c. let s : suc (height r) < height l = (ltb-eq-true_iff (suc (height r)) (height l)).0 c in
          let q = rotR-ok l x r bl br (omega (s)) in
          (q.0, omega (s, q.1, q.2), omega (s, q.1, q.2), λ p1 p2. absurd (omega (s, p1))))
      (λ c. let s : height l ≤ suc (height r) = (ltb-eq-false_iff (suc (height r)) (height l)).0 c in
          split (λ (t : Tree). BalOk t (height l) (height r))
            (ltb (suc (height l)) (height r)) (rotL l x r) (mk l x r)
            (λ c2. let s2 : suc (height l) < height r = (ltb-eq-true_iff (suc (height l)) (height r)).0 c2 in
                let q = rotL-ok l x r bl br (omega (s2)) in
                (q.0, omega (s2, q.1, q.2), omega (s2, q.1, q.2), λ p1 p2. absurd (omega (s2, p2))))
            (λ c2. let s2 : height r ≤ suc (height l) = (ltb-eq-false_iff (suc (height l)) (height r)).0 c2 in
                ((refl, s, s2, bl, br), omega, omega, λ p1 p2. refl)))

heights : (h hl hr hl2 H : ℕ) → h ≡ suc (max hl hr) → hl ≤ suc hr → hr ≤ suc hl → hl ≤ hl2 → hl2 ≤ suc hl →
    max hl2 hr ≤ H → H ≤ suc (max hl2 hr) → (hl2 ≤ suc hr → hr ≤ suc hl2 → H ≡ suc (max hl2 hr)) →
    (h ≤ H) × (H ≤ suc h)
heights h hl hr hl2 H e p1 p2 p3 p4 q1 q2 q3 =
    elim (le-or hl2 (suc hr)) [
      inl s ↦ let ee : H ≡ suc (max hl2 hr) = q3 s (omega (p2, p3)) in (omega (ee), omega (ee))
    | inr s2 ↦ (omega (s2), omega (s2)) ]

insert-ok : (k : ℕ) (t : Tree) → Balanced t →
    Balanced (avl-insert k t) × (height t ≤ height (avl-insert k t)) × (height (avl-insert k t) ≤ suc (height t))
unfolding avl-insert
insert-ok k leaf b = ((refl, omega, omega, tt, tt), omega, omega)
insert-ok k (node h l y r) b =
    split (λ (t : Tree). Balanced t × (h ≤ height t) × (height t ≤ suc h))
      (ltb k y) (bal (avl-insert k l) y r)
      (cond (ltb y k) (bal l y (avl-insert k r)) (node h l y r))
      (λ c. let ih = insert-ok k l b.3 in
          let q = bal-ok (avl-insert k l) y r ih.0 b.4 (omega (ih.2, b.1)) (omega (ih.1, b.2)) in
          let hs = heights h (height l) (height r) (height (avl-insert k l)) (height (bal (avl-insert k l) y r))
                b.0 b.1 b.2 ih.1 ih.2 q.1 q.2 q.3 in
          (q.0, hs.0, hs.1))
      (λ c. split (λ (t : Tree). Balanced t × (h ≤ height t) × (height t ≤ suc h))
          (ltb y k) (bal l y (avl-insert k r)) (node h l y r)
          (λ c2. let ih = insert-ok k r b.4 in
              let q = bal-ok l y (avl-insert k r) b.3 ih.0 (omega (ih.1, b.1)) (omega (ih.2, b.2)) in
              let hs = heights h (height r) (height l) (height (avl-insert k r)) (height (bal l y (avl-insert k r)))
                    (omega (b.0)) b.2 b.1 ih.1 ih.2 (omega (q.1)) (omega (q.2)) (λ a1 a2. omega (q.3 a2 a1)) in
              (q.0, hs.0, hs.1))
          (λ c2. (b, omega, omega)))

pub solution : Contract
solution = record {
    insert = avl-insert;
    ordered = ordered-ok;
    balanced = λ k t b. (insert-ok k t b).0;
    members = members-ok }
```

I haven't seen any checker output yet, so this is a first full attempt and nothing in it is confirmed. Insert rebalances through two rotation helpers (`rotR`/`rotL`, each falling back to a double rotation), and it leaves the tree unchanged when the key is already there.
- **Order:** the in-order keys of the new tree equal `ins k (keys t)`, a plain insert into a sorted list, and that list insert keeps the keys ascending.
- **Members:** rebalancing never changes the key list, and membership splits over `++`.
- **Balance:** each rotation case gives exact height bounds, which `omega` checks with `max`.
Unconfirmed guesses: that `++` and `cond` compute, that the `record { … }` and untyped `let` syntax are right, and the import paths of `subst` and `inl`/`inr`.