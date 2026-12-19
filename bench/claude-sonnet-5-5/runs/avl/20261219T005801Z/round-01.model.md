```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌<◌, ◌≤◌, max
from challenge.Spec use Ascending, Balanced, Contract, Tree, height, keys, leaf, member, node
from native.Bool use eqb, ltb, ltb-eq-false_iff, ltb-eq-true_iff
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Path use ap, refl, subst⁻¹, sym, ◌∙◌, ◌≡◌

-- ---------------------------------------------------------------- list predicates

abbrev AllLt : List ℕ → ℕ → Type 0
AllLt [] b = Unit
AllLt (x ∷ xs) b = (x < b) × AllLt xs b

abbrev AllGt : ℕ → List ℕ → Type 0
AllGt a [] = Unit
AllGt a (x ∷ xs) = (a < x) × AllGt a xs

abbrev SortedL : List ℕ → Type 0
SortedL [] = Unit
SortedL (x ∷ xs) = AllGt x xs × SortedL xs

app-assoc : (xs ys zs : List ℕ) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
app-assoc [] ys zs = refl
app-assoc (x ∷ xs) ys zs = ap (λ (r : List ℕ). x ∷ r) (app-assoc xs ys zs)

allLt-app : (xs ys : List ℕ) (b : ℕ) → AllLt xs b → AllLt ys b → AllLt (xs ++ ys) b
allLt-app [] ys b hx hy = hy
allLt-app (x ∷ xs) ys b hx hy = (hx.0, allLt-app xs ys b hx.1 hy)

allLt-app-l : (xs ys : List ℕ) (b : ℕ) → AllLt (xs ++ ys) b → AllLt xs b
allLt-app-l [] ys b h = tt
allLt-app-l (x ∷ xs) ys b h = (h.0, allLt-app-l xs ys b h.1)

allLt-app-r : (xs ys : List ℕ) (b : ℕ) → AllLt (xs ++ ys) b → AllLt ys b
allLt-app-r [] ys b h = h
allLt-app-r (x ∷ xs) ys b h = allLt-app-r xs ys b h.1

allGt-app : (a : ℕ) (xs ys : List ℕ) → AllGt a xs → AllGt a ys → AllGt a (xs ++ ys)
allGt-app a [] ys hx hy = hy
allGt-app a (x ∷ xs) ys hx hy = (hx.0, allGt-app a xs ys hx.1 hy)

allGt-app-l : (a : ℕ) (xs ys : List ℕ) → AllGt a (xs ++ ys) → AllGt a xs
allGt-app-l a [] ys h = tt
allGt-app-l a (x ∷ xs) ys h = (h.0, allGt-app-l a xs ys h.1)

allGt-app-r : (a : ℕ) (xs ys : List ℕ) → AllGt a (xs ++ ys) → AllGt a ys
allGt-app-r a [] ys h = h
allGt-app-r a (x ∷ xs) ys h = allGt-app-r a xs ys h.1

allGt-trans : (a k : ℕ) (ys : List ℕ) → a < k → AllGt k ys → AllGt a ys
allGt-trans a k [] h g = tt
allGt-trans a k (y ∷ ys) h g = (omega (h, g.0), allGt-trans a k ys h g.1)

sorted-app : (xs : List ℕ) (k : ℕ) (ys : List ℕ)
  → SortedL xs → SortedL ys → AllLt xs k → AllGt k ys → SortedL (xs ++ (k ∷ ys))
sorted-app [] k ys sx sy lx gy = (gy, sy)
sorted-app (z ∷ zs) k ys sx sy lx gy =
  ( allGt-app z zs (k ∷ ys) sx.0 (lx.0, allGt-trans z k ys lx.0 gy)
  , sorted-app zs k ys sx.1 sy lx.1 gy )

sorted-app-inv : (xs : List ℕ) (k : ℕ) (ys : List ℕ)
  → SortedL (xs ++ (k ∷ ys)) → SortedL xs × SortedL ys × AllLt xs k × AllGt k ys
sorted-app-inv [] k ys s = (tt, s.1, tt, s.0)
sorted-app-inv (z ∷ zs) k ys s =
  ( (allGt-app-l z zs (k ∷ ys) s.0, (sorted-app-inv zs k ys s.1).0)
  , (sorted-app-inv zs k ys s.1).1
  , ((allGt-app-r z zs (k ∷ ys) s.0).0, (sorted-app-inv zs k ys s.1).2)
  , (sorted-app-inv zs k ys s.1).3 )

asc-sorted-go : (xs : List ℕ) (x : ℕ) → Ascending (x ∷ xs) → AllGt x xs × SortedL xs
asc-sorted-go [] x a = (tt, tt)
asc-sorted-go (y ∷ rest) x a =
  ( (a.0, allGt-trans x y rest a.0 ((asc-sorted-go rest y a.1).0))
  , asc-sorted-go rest y a.1 )

asc-sorted : (xs : List ℕ) → Ascending xs → SortedL xs
asc-sorted [] a = tt
asc-sorted (x ∷ xs) a = asc-sorted-go xs x a

sorted-asc-go : (xs : List ℕ) (x : ℕ) → (AllGt x xs × SortedL xs) → Ascending (x ∷ xs)
sorted-asc-go [] x s = tt
sorted-asc-go (y ∷ rest) x s = (s.0.0, sorted-asc-go rest y s.1)

sorted-asc : (xs : List ℕ) → SortedL xs → Ascending xs
sorted-asc [] s = tt
sorted-asc (x ∷ xs) s = sorted-asc-go xs x s

-- ---------------------------------------------------------------- Bool lemmas

cond-assoc : (a b c : Bool) → cond (cond a true b) true c ≡ cond a true (cond b true c)
cond-assoc true b c = refl
cond-assoc false b c = refl

absorb : (b e r : Bool) → cond b true (cond e true r) ≡ cond e true (cond b true (cond e true r))
absorb true true r = refl
absorb false true r = refl
absorb b false r = refl

mv : (a b e r : Bool)
  → cond b true (cond e true (cond a true r)) ≡ cond a true (cond b true (cond e true r))
mv false b e r = refl
mv true true e r = refl
mv true false true r = refl
mv true false false r = refl

member-app : (y : ℕ) (xs ys : List ℕ) → member y (xs ++ ys) ≡ cond (member y xs) true (member y ys)
member-app y [] ys = refl
member-app y (z ∷ zs) ys =
    ap (λ (w : Bool). cond (eqb y z) true w) (member-app y zs ys)
    ∙ sym (cond-assoc (eqb y z) (member y zs) (member y ys))

mem-same : (y x : ℕ) (xs ys : List ℕ)
  → member y (xs ++ (x ∷ ys)) ≡ cond (eqb y x) true (member y (xs ++ (x ∷ ys)))
mem-same y x xs ys =
    member-app y xs (x ∷ ys)
    ∙ absorb (member y xs) (eqb y x) (member y ys)
    ∙ ap (λ (w : Bool). cond (eqb y x) true w) (sym (member-app y xs (x ∷ ys)))

-- ---------------------------------------------------------------- decisions with proofs

data Shape (a b : ℕ) : Type 0 where
  heavyL : suc b < a → Shape a b
  heavyR : suc a < b → Shape a b
  fine : a ≤ suc b → b ≤ suc a → Shape a b

shape2 : (a b : ℕ) (c : Bool) → ltb (suc a) b ≡ c → a ≤ suc b → Shape a b
shape2 a b true e h = heavyR ((ltb-eq-true_iff (suc a) b).0 e)
shape2 a b false e h = fine h ((ltb-eq-false_iff (suc a) b).0 e)

shape1 : (a b : ℕ) (c : Bool) → ltb (suc b) a ≡ c → Shape a b
shape1 a b true e = heavyL ((ltb-eq-true_iff (suc b) a).0 e)
shape1 a b false e = shape2 a b (ltb (suc a) b) refl ((ltb-eq-false_iff (suc b) a).0 e)

shapeOf : (a b : ℕ) → Shape a b
shapeOf a b = shape1 a b (ltb (suc b) a) refl

data Le2 (a b : ℕ) : Type 0 where
  isGe : b ≤ a → Le2 a b
  isLt : a < b → Le2 a b

le2-go : (a b : ℕ) (c : Bool) → ltb a b ≡ c → Le2 a b
le2-go a b true e = isLt ((ltb-eq-true_iff a b).0 e)
le2-go a b false e = isGe ((ltb-eq-false_iff a b).0 e)

le2Of : (a b : ℕ) → Le2 a b
le2Of a b = le2-go a b (ltb a b) refl

data Cmp (a b : ℕ) : Type 0 where
  cLt : a < b → Cmp a b
  cGt : b < a → Cmp a b
  cEq : a ≡ b → Cmp a b

cmp2 : (a b : ℕ) (c : Bool) → ltb b a ≡ c → b ≤ a → Cmp a b
cmp2 a b true e h = cGt ((ltb-eq-true_iff b a).0 e)
cmp2 a b false e h = cEq (omega ((ltb-eq-false_iff b a).0 e))

cmp1 : (a b : ℕ) (c : Bool) → ltb a b ≡ c → Cmp a b
cmp1 a b true e = cLt ((ltb-eq-true_iff a b).0 e)
cmp1 a b false e = cmp2 a b (ltb b a) refl ((ltb-eq-false_iff a b).0 e)

cmpK : (a b : ℕ) → Cmp a b
cmpK a b = cmp1 a b (ltb a b) refl

-- ---------------------------------------------------------------- the algorithm

abbrev mk : Tree → ℕ → Tree → Tree
mk l k r = node (suc (max (height l) (height r))) l k r

balL2 : Tree → ℕ → Tree → ℕ → Tree → Tree
balL2 ll lk leaf k r = mk ll lk (mk leaf k r)
balL2 ll lk (node h2 lrl lrk lrr) k r = mk (mk ll lk lrl) lrk (mk lrr k r)

balL1 : (h : ℕ) (ll : Tree) (lk : ℕ) (lr : Tree) (k : ℕ) (r : Tree)
  → Le2 (height ll) (height lr) → Tree
balL1 h ll lk lr k r (isGe g) = mk ll lk (mk lr k r)
balL1 h ll lk lr k r (isLt g) = balL2 ll lk lr k r

balL : Tree → ℕ → Tree → Tree
balL leaf k r = mk leaf k r
balL (node h ll lk lr) k r = balL1 h ll lk lr k r (le2Of (height ll) (height lr))

balR2 : Tree → ℕ → Tree → ℕ → Tree → Tree
balR2 l k leaf rk rr = mk l k (mk leaf rk rr)
balR2 l k (node h2 rll rlk rlr) rk rr = mk (mk l k rll) rlk (mk rlr rk rr)

balR1 : (l : Tree) (k : ℕ) (h : ℕ) (rl : Tree) (rk : ℕ) (rr : Tree)
  → Le2 (height rr) (height rl) → Tree
balR1 l k h rl rk rr (isGe g) = mk (mk l k rl) rk rr
balR1 l k h rl rk rr (isLt g) = balR2 l k rl rk rr

balR : Tree → ℕ → Tree → Tree
balR l k leaf = mk l k leaf
balR l k (node h rl rk rr) = balR1 l k h rl rk rr (le2Of (height rr) (height rl))

bal1 : (l : Tree) (k : ℕ) (r : Tree) → Shape (height l) (height r) → Tree
bal1 l k r (heavyL g) = balL l k r
bal1 l k r (heavyR g) = balR l k r
bal1 l k r (fine f1 f2) = mk l k r

bal : Tree → ℕ → Tree → Tree
bal l k r = bal1 l k r (shapeOf (height l) (height r))

ins1 : (k h : ℕ) (l : Tree) (x : ℕ) (r il ir : Tree) → Cmp k x → Tree
ins1 k h l x r il ir (cLt g) = bal il x r
ins1 k h l x r il ir (cGt g) = bal l x ir
ins1 k h l x r il ir (cEq g) = node h l x r

ins : ℕ → Tree → Tree
ins k leaf = node (suc zero) leaf k leaf
ins k (node h l x r) = ins1 k h l x r (ins k l) (ins k r) (cmpK k x)

-- ---------------------------------------------------------------- keys of bal

rot-lr-keys : (a b c d : List ℕ) (x y z : ℕ)
  → ((a ++ (x ∷ b)) ++ (y ∷ (c ++ (z ∷ d)))) ≡ ((a ++ (x ∷ (b ++ (y ∷ c)))) ++ (z ∷ d))
rot-lr-keys a b c d x y z =
    app-assoc a (x ∷ b) (y ∷ (c ++ (z ∷ d)))
    ∙ sym (app-assoc a (x ∷ (b ++ (y ∷ c))) (z ∷ d)
           ∙ ap (λ (w : List ℕ). a ++ (x ∷ w)) (app-assoc b (y ∷ c) (z ∷ d)))

rot-rl-keys : (a b c e : List ℕ) (x y z : ℕ)
  → ((a ++ (x ∷ b)) ++ (y ∷ (c ++ (z ∷ e)))) ≡ (a ++ (x ∷ ((b ++ (y ∷ c)) ++ (z ∷ e))))
rot-rl-keys a b c e x y z =
    app-assoc a (x ∷ b) (y ∷ (c ++ (z ∷ e)))
    ∙ ap (λ (w : List ℕ). a ++ (x ∷ w)) (sym (app-assoc b (y ∷ c) (z ∷ e)))

balL2-keys : (ll : Tree) (lk : ℕ) (lr : Tree) (k : ℕ) (r : Tree)
  → keys (balL2 ll lk lr k r) ≡ (keys ll ++ (lk ∷ keys lr)) ++ (k ∷ keys r)
unfolding balL2
balL2-keys ll lk leaf k r = sym (app-assoc (keys ll) (lk ∷ []) (k ∷ keys r))
balL2-keys ll lk (node h2 lrl lrk lrr) k r =
  rot-lr-keys (keys ll) (keys lrl) (keys lrr) (keys r) lk lrk k

balL1-keys : (h : ℕ) (ll : Tree) (lk : ℕ) (lr : Tree) (k : ℕ) (r : Tree)
  → (c : Le2 (height ll) (height lr))
  → keys (balL1 h ll lk lr k r c) ≡ (keys ll ++ (lk ∷ keys lr)) ++ (k ∷ keys r)
unfolding balL1
balL1-keys h ll lk lr k r (isGe g) = sym (app-assoc (keys ll) (lk ∷ keys lr) (k ∷ keys r))
balL1-keys h ll lk lr k r (isLt g) = balL2-keys ll lk lr k r

balL-keys : (l : Tree) (k : ℕ) (r : Tree) → keys (balL l k r) ≡ keys l ++ (k ∷ keys r)
unfolding balL
balL-keys leaf k r = refl
balL-keys (node h ll lk lr) k r = balL1-keys h ll lk lr k r (le2Of (height ll) (height lr))

balR2-keys : (l : Tree) (k : ℕ) (rl : Tree) (rk : ℕ) (rr : Tree)
  → keys (balR2 l k rl rk rr) ≡ keys l ++ (k ∷ (keys rl ++ (rk ∷ keys rr)))
unfolding balR2
balR2-keys l k leaf rk rr = refl
balR2-keys l k (node h2 rll rlk rlr) rk rr =
  rot-rl-keys (keys l) (keys rll) (keys rlr) (keys rr) k rlk rk

balR1-keys : (l : Tree) (k : ℕ) (h : ℕ) (rl : Tree) (rk : ℕ) (rr : Tree)
  → (c : Le2 (height rr) (height rl))
  → keys (balR1 l k h rl rk rr c) ≡ keys l ++ (k ∷ (keys rl ++ (rk ∷ keys rr)))
unfolding balR1
balR1-keys l k h rl rk rr (isGe g) = app-assoc (keys l) (k ∷ keys rl) (rk ∷ keys rr)
balR1-keys l k h rl rk rr (isLt g) = balR2-keys l k rl rk rr

balR-keys : (l : Tree) (k : ℕ) (r : Tree) → keys (balR l k r) ≡ keys l ++ (k ∷ keys r)
unfolding balR
balR-keys l k leaf = refl
balR-keys l k (node h rl rk rr) = balR1-keys l k h rl rk rr (le2Of (height rr) (height rl))

bal1-keys : (l : Tree) (k : ℕ) (r : Tree) (s : Shape (height l) (height r))
  → keys (bal1 l k r s) ≡ keys l ++ (k ∷ keys r)
unfolding bal1
bal1-keys l k r (heavyL g) = balL-keys l k r
bal1-keys l k r (heavyR g) = balR-keys l k r
bal1-keys l k r (fine f1 f2) = refl

bal-keys : (l : Tree) (k : ℕ) (r : Tree) → keys (bal l k r) ≡ keys l ++ (k ∷ keys r)
unfolding bal
bal-keys l k r = bal1-keys l k r (shapeOf (height l) (height r))

-- ---------------------------------------------------------------- balance of bal

abbrev Post : ℕ → Tree → Type 0
Post m t = Balanced t × (suc m ≤ height t) × (height t ≤ suc (suc m))

balL2-spec : (h : ℕ) (ll : Tree) (lk : ℕ) (lr : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced (node h ll lk lr) → Balanced r
  → h0 ≤ h → h ≤ suc h0 → h0 ≤ suc (height r) → height r ≤ suc h0 → suc (height r) < h
  → height ll < height lr
  → Post (max h0 (height r)) (balL2 ll lk lr k r)
unfolding balL2
balL2-spec h ll lk leaf k r h0 bl br p1 p2 p3 p4 g g2 = absurd omega
balL2-spec h ll lk (node h2 lrl lrk lrr) k r h0 bl br p1 p2 p3 p4 g g2 =
  ( ( refl
    , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
    , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
    , ( refl
      , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
      , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
      , bl.3
      , bl.4.3 )
    , ( refl
      , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
      , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
      , bl.4.4
      , br ) )
  , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2)
  , omega (bl.0, bl.1, bl.2, bl.4.0, bl.4.1, bl.4.2) )

balL1-spec : (h : ℕ) (ll : Tree) (lk : ℕ) (lr : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced (node h ll lk lr) → Balanced r
  → h0 ≤ h → h ≤ suc h0 → h0 ≤ suc (height r) → height r ≤ suc h0 → suc (height r) < h
  → (c : Le2 (height ll) (height lr))
  → Post (max h0 (height r)) (balL1 h ll lk lr k r c)
unfolding balL1
balL1-spec h ll lk lr k r h0 bl br p1 p2 p3 p4 g (isGe g2) =
  ( ( refl
    , omega (bl.0, bl.1, bl.2, g2)
    , omega (bl.0, bl.1, bl.2, g2)
    , bl.3
    , ( refl
      , omega (bl.0, bl.1, bl.2, g2)
      , omega (bl.0, bl.1, bl.2, g2)
      , bl.4
      , br ) )
  , omega (bl.0, bl.1, bl.2, g2)
  , omega (bl.0, bl.1, bl.2, g2) )
balL1-spec h ll lk lr k r h0 bl br p1 p2 p3 p4 g (isLt g2) =
  balL2-spec h ll lk lr k r h0 bl br p1 p2 p3 p4 g g2

balL-spec : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height l → height l ≤ suc h0 → h0 ≤ suc (height r) → height r ≤ suc h0
  → suc (height r) < height l
  → Post (max h0 (height r)) (balL l k r)
unfolding balL
balL-spec leaf k r h0 bl br p1 p2 p3 p4 g = absurd omega
balL-spec (node h ll lk lr) k r h0 bl br p1 p2 p3 p4 g =
  balL1-spec h ll lk lr k r h0 bl br p1 p2 p3 p4 g (le2Of (height ll) (height lr))

balR2-spec : (l : Tree) (k : ℕ) (h : ℕ) (rl : Tree) (rk : ℕ) (rr : Tree) (h0 : ℕ)
  → Balanced l → Balanced (node h rl rk rr)
  → h0 ≤ h → h ≤ suc h0 → h0 ≤ suc (height l) → height l ≤ suc h0 → suc (height l) < h
  → height rr < height rl
  → Post (max (height l) h0) (balR2 l k rl rk rr)
unfolding balR2
balR2-spec l k h leaf rk rr h0 bl br p1 p2 p3 p4 g g2 = absurd omega
balR2-spec l k h (node h2 rll rlk rlr) rk rr h0 bl br p1 p2 p3 p4 g g2 =
  ( ( refl
    , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
    , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
    , ( refl
      , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
      , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
      , bl
      , br.3.3 )
    , ( refl
      , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
      , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
      , br.3.4
      , br.4 ) )
  , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2)
  , omega (br.0, br.1, br.2, br.3.0, br.3.1, br.3.2) )

balR1-spec : (l : Tree) (k : ℕ) (h : ℕ) (rl : Tree) (rk : ℕ) (rr : Tree) (h0 : ℕ)
  → Balanced l → Balanced (node h rl rk rr)
  → h0 ≤ h → h ≤ suc h0 → h0 ≤ suc (height l) → height l ≤ suc h0 → suc (height l) < h
  → (c : Le2 (height rr) (height rl))
  → Post (max (height l) h0) (balR1 l k h rl rk rr c)
unfolding balR1
balR1-spec l k h rl rk rr h0 bl br p1 p2 p3 p4 g (isGe g2) =
  ( ( refl
    , omega (br.0, br.1, br.2, g2)
    , omega (br.0, br.1, br.2, g2)
    , ( refl
      , omega (br.0, br.1, br.2, g2)
      , omega (br.0, br.1, br.2, g2)
      , bl
      , br.3 )
    , br.4 )
  , omega (br.0, br.1, br.2, g2)
  , omega (br.0, br.1, br.2, g2) )
balR1-spec l k h rl rk rr h0 bl br p1 p2 p3 p4 g (isLt g2) =
  balR2-spec l k h rl rk rr h0 bl br p1 p2 p3 p4 g g2

balR-spec : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height r → height r ≤ suc h0 → h0 ≤ suc (height l) → height l ≤ suc h0
  → suc (height l) < height r
  → Post (max (height l) h0) (balR l k r)
unfolding balR
balR-spec l k leaf h0 bl br p1 p2 p3 p4 g = absurd omega
balR-spec l k (node h rl rk rr) h0 bl br p1 p2 p3 p4 g =
  balR1-spec l k h rl rk rr h0 bl br p1 p2 p3 p4 g (le2Of (height rr) (height rl))

bal1-specL : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height l → height l ≤ suc h0 → h0 ≤ suc (height r) → height r ≤ suc h0
  → (s : Shape (height l) (height r))
  → Post (max h0 (height r)) (bal1 l k r s)
unfolding bal1
bal1-specL l k r h0 bl br p1 p2 p3 p4 (heavyL g) = balL-spec l k r h0 bl br p1 p2 p3 p4 g
bal1-specL l k r h0 bl br p1 p2 p3 p4 (heavyR g) = absurd omega
bal1-specL l k r h0 bl br p1 p2 p3 p4 (fine f1 f2) = ((refl, f1, f2, bl, br), omega, omega)

bal-specL : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height l → height l ≤ suc h0 → h0 ≤ suc (height r) → height r ≤ suc h0
  → Post (max h0 (height r)) (bal l k r)
unfolding bal
bal-specL l k r h0 bl br p1 p2 p3 p4 =
  bal1-specL l k r h0 bl br p1 p2 p3 p4 (shapeOf (height l) (height r))

bal1-specR : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height r → height r ≤ suc h0 → h0 ≤ suc (height l) → height l ≤ suc h0
  → (s : Shape (height l) (height r))
  → Post (max (height l) h0) (bal1 l k r s)
unfolding bal1
bal1-specR l k r h0 bl br p1 p2 p3 p4 (heavyL g) = absurd omega
bal1-specR l k r h0 bl br p1 p2 p3 p4 (heavyR g) = balR-spec l k r h0 bl br p1 p2 p3 p4 g
bal1-specR l k r h0 bl br p1 p2 p3 p4 (fine f1 f2) = ((refl, f1, f2, bl, br), omega, omega)

bal-specR : (l : Tree) (k : ℕ) (r : Tree) (h0 : ℕ)
  → Balanced l → Balanced r
  → h0 ≤ height r → height r ≤ suc h0 → h0 ≤ suc (height l) → height l ≤ suc h0
  → Post (max (height l) h0) (bal l k r)
unfolding bal
bal-specR l k r h0 bl br p1 p2 p3 p4 =
  bal1-specR l k r h0 bl br p1 p2 p3 p4 (shapeOf (height l) (height r))

-- ---------------------------------------------------------------- insertion keeps balance

abbrev InsOk : Tree → Tree → Type 0
InsOk t u = Balanced u × (height t ≤ height u) × (height u ≤ suc (height t))

post-ins : (h : ℕ) (l : Tree) (x : ℕ) (r u : Tree)
  → h ≡ suc (max (height l) (height r))
  → Post (max (height l) (height r)) u
  → InsOk (node h l x r) u
post-ins h l x r u e sp = (sp.0, omega (e, sp.1), omega (e, sp.2))

ins1-spec : (k h : ℕ) (l : Tree) (x : ℕ) (r : Tree)
  → Balanced (node h l x r) → InsOk l (ins k l) → InsOk r (ins k r)
  → (c : Cmp k x)
  → InsOk (node h l x r) (ins1 k h l x r (ins k l) (ins k r) c)
unfolding ins1
ins1-spec k h l x r bt il ir (cLt g) =
  post-ins h l x r (bal (ins k l) x r) bt.0
    (bal-specL (ins k l) x r (height l) il.0 bt.4 il.1 il.2 bt.1 bt.2)
ins1-spec k h l x r bt il ir (cGt g) =
  post-ins h l x r (bal l x (ins k r)) bt.0
    (bal-specR l x (ins k r) (height r) bt.3 ir.0 ir.1 ir.2 bt.2 bt.1)
ins1-spec k h l x r bt il ir (cEq g) = (bt, omega, omega)

ins-spec : (k : ℕ) (t : Tree) → Balanced t → InsOk t (ins k t)
unfolding ins
ins-spec k leaf bt = ((omega, omega, omega, tt, tt), omega, omega)
ins-spec k (node h l x r) bt =
  ins1-spec k h l x r bt (ins-spec k l bt.3) (ins-spec k r bt.4) (cmpK k x)

balanced-thm : (k : ℕ) (t : Tree) → Balanced t → Balanced (ins k t)
balanced-thm k t bt = (ins-spec k t bt).0

-- ---------------------------------------------------------------- insertion keeps order

ins-lt1 : (k h : ℕ) (l : Tree) (x : ℕ) (r : Tree) (b : ℕ)
  → (AllLt (keys l) b → k < b → AllLt (keys (ins k l)) b)
  → (AllLt (keys r) b → k < b → AllLt (keys (ins k r)) b)
  → (c : Cmp k x)
  → AllLt (keys (node h l x r)) b → k < b
  → AllLt (keys (ins1 k h l x r (ins k l) (ins k r) c)) b
unfolding ins1
ins-lt1 k h l x r b ihl ihr (cLt g) hh kb =
  subst⁻¹ (λ (zs : List ℕ). AllLt zs b) (bal-keys (ins k l) x r)
    (allLt-app (keys (ins k l)) (x ∷ keys r) b
      (ihl (allLt-app-l (keys l) (x ∷ keys r) b hh) kb)
      (allLt-app-r (keys l) (x ∷ keys r) b hh))
ins-lt1 k h l x r b ihl ihr (cGt g) hh kb =
  subst⁻¹ (λ (zs : List ℕ). AllLt zs b) (bal-keys l x (ins k r))
    (allLt-app (keys l) (x ∷ keys (ins k r)) b
      (allLt-app-l (keys l) (x ∷ keys r) b hh)
      ( ((allLt-app-r (keys l) (x ∷ keys r) b hh).0)
      , ihr (((allLt-app-r (keys l) (x ∷ keys r) b hh).1)) kb ))
ins-lt1 k h l x r b ihl ihr (cEq g) hh kb = hh

ins-lt : (k : ℕ) (t : Tree) (b : ℕ) → AllLt (keys t) b → k < b → AllLt (keys (ins k t)) b
unfolding ins
ins-lt k leaf b hh kb = (kb, tt)
ins-lt k (node h l x r) b hh kb =
  ins-lt1 k h l x r b (ins-lt k l b) (ins-lt k r b) (cmpK k x) hh kb

ins-gt1 : (k h : ℕ) (l : Tree) (x : ℕ) (r : Tree) (a : ℕ)
  → (AllGt a (keys l) → a < k → AllGt a (keys (ins k l)))
  → (AllGt a (keys r) → a < k → AllGt a (keys (ins k r)))
  → (c : Cmp k x)
  → AllGt a (keys (node h l x r)) → a < k
  → AllGt a (keys (ins1 k h l x r (ins k l) (ins k r) c))
unfolding ins1
ins-gt1 k h l x r a ihl ihr (cLt g) hh ak =
  subst⁻¹ (λ (zs : List ℕ). AllGt a zs) (bal-keys (ins k l) x r)
    (allGt-app a (keys (ins k l)) (x ∷ keys r)
      (ihl (allGt-app-l a (keys l) (x ∷ keys r) hh) ak)
      (allGt-app-r a (keys l) (x ∷ keys r) hh))
ins-gt1 k h l x r a ihl ihr (cGt g) hh ak =
  subst⁻¹ (λ (zs : List ℕ). AllGt a zs) (bal-keys l x (ins k r))
    (allGt-app a (keys l) (x ∷ keys (ins k r))
      (allGt-app-l a (keys l) (x ∷ keys r) hh)
      ( ((allGt-app-r a (keys l) (x ∷ keys r) hh).0)
      , ihr (((allGt-app-r a (keys l) (x ∷ keys r) hh).1)) ak ))
ins-gt1 k h l x r a ihl ihr (cEq g) hh ak = hh

ins-gt : (k : ℕ) (t : Tree) (a : ℕ) → AllGt a (keys t) → a < k → AllGt a (keys (ins k t))
unfolding ins
ins-gt k leaf a hh ak = (ak, tt)
ins-gt k (node h l x r) a hh ak =
  ins-gt1 k h l x r a (ins-gt k l a) (ins-gt k r a) (cmpK k x) hh ak

ord1 : (k h : ℕ) (l : Tree) (x : ℕ) (r : Tree)
  → (SortedL (keys l) → SortedL (keys (ins k l)))
  → (SortedL (keys r) → SortedL (keys (ins k r)))
  → (c : Cmp k x)
  → SortedL (keys (node h l x r))
  → SortedL (keys (ins1 k h l x r (ins k l) (ins k r) c))
unfolding ins1
ord1 k h l x r ihl ihr (cLt g) s =
  subst⁻¹ SortedL (bal-keys (ins k l) x r)
    (sorted-app (keys (ins k l)) x (keys r)
      (ihl ((sorted-app-inv (keys l) x (keys r) s).0))
      ((sorted-app-inv (keys l) x (keys r) s).1)
      (ins-lt k l x ((sorted-app-inv (keys l) x (keys r) s).2) g)
      ((sorted-app-inv (keys l) x (keys r) s).3))
ord1 k h l x r ihl ihr (cGt g) s =
  subst⁻¹ SortedL (bal-keys l x (ins k r))
    (sorted-app (keys l) x (keys (ins k r))
      ((sorted-app-inv (keys l) x (keys r) s).0)
      (ihr ((sorted-app-inv (keys l) x (keys r) s).1))
      ((sorted-app-inv (keys l) x (keys r) s).2)
      (ins-gt k r x ((sorted-app-inv (keys l) x (keys r) s).3) g))
ord1 k h l x r ihl ihr (cEq g) s = s

ord : (k : ℕ) (t : Tree) → SortedL (keys t) → SortedL (keys (ins k t))
unfolding ins
ord k leaf s = (tt, tt)
ord k (node h l x r) s = ord1 k h l x r (ord k l) (ord k r) (cmpK k x) s

ordered-thm : (k : ℕ) (t : Tree) → Ascending (keys t) → Ascending (keys (ins k t))
ordered-thm k t a = sorted-asc (keys (ins k t)) (ord k t (asc-sorted (keys t) a))

-- ---------------------------------------------------------------- insertion adds exactly its key

mem1 : (k y h : ℕ) (l : Tree) (x : ℕ) (r : Tree)
  → member y (keys (ins k l)) ≡ cond (eqb y k) true (member y (keys l))
  → member y (keys (ins k r)) ≡ cond (eqb y k) true (member y (keys r))
  → (c : Cmp k x)
  → member y (keys (ins1 k h l x r (ins k l) (ins k r) c))
      ≡ cond (eqb y k) true (member y (keys (node h l x r)))
unfolding ins1
mem1 k y h l x r ihl ihr (cLt g) =
    ap (λ (zs : List ℕ). member y zs) (bal-keys (ins k l) x r)
    ∙ member-app y (keys (ins k l)) (x ∷ keys r)
    ∙ ap (λ (w : Bool). cond w true (member y (x ∷ keys r))) ihl
    ∙ cond-assoc (eqb y k) (member y (keys l)) (member y (x ∷ keys r))
    ∙ ap (λ (w : Bool). cond (eqb y k) true w) (sym (member-app y (keys l) (x ∷ keys r)))
mem1 k y h l x r ihl ihr (cGt g) =
    ap (λ (zs : List ℕ). member y zs) (bal-keys l x (ins k r))
    ∙ member-app y (keys l) (x ∷ keys (ins k r))
    ∙ ap (λ (w : Bool). cond (member y (keys l)) true (cond (eqb y x) true w)) ihr
    ∙ mv (eqb y k) (member y (keys l)) (eqb y x) (member y (keys r))
    ∙ ap (λ (w : Bool). cond (eqb y k) true w) (sym (member-app y (keys l) (x ∷ keys r)))
mem1 k y h l x r ihl ihr (cEq g) =
    mem-same y x (keys l) (keys r)
    ∙ ap (λ (z : ℕ). cond (eqb y z) true (member y (keys l ++ (x ∷ keys r)))) (sym g)

mem-spec : (k y : ℕ) (t : Tree)
  → member y (keys (ins k t)) ≡ cond (eqb y k) true (member y (keys t))
unfolding ins
mem-spec k y leaf = refl
mem-spec k y (node h l x r) = mem1 k y h l x r (mem-spec k y l) (mem-spec k y r) (cmpK k x)

members-thm : (k x : ℕ) (t : Tree)
  → member x (keys (ins k t)) ≡ cond (eqb x k) true (member x (keys t))
members-thm k x t = mem-spec k x t

-- ---------------------------------------------------------------- the contract

pub solution : Contract
solution = record {
  insert = ins;
  ordered = ordered-thm;
  balanced = balanced-thm;
  members = members-thm;
}
```

This is a first full attempt, and I haven't run it through the checker. I had no way to run it here, so it's untested.

- **Algorithm:** `ins` is the textbook AVL insert. `bal` dispatches through small decision types (`Shape`, `Le2`, `Cmp`) that carry their inequality proofs, so the rotations can use `omega`.
- **Balance:** the proof is in `bal-specL` and `bal-specR`, with the arithmetic in the single and double rotation lemmas (`balL1-spec`, `balL2-spec` and their right-hand twins).
- **Keys:** `bal-keys` holds with no balance assumption, using `app-assoc`. That is what lets `ordered` and `members` hold for any tree, since the spec doesn't require `t` to be balanced there.
- **Order:** `Ascending` is converted to a bound-carrying `SortedL` and back, with `ins-lt` and `ins-gt` as the bound lemmas.
- **Membership:** it goes through `member-app` and a few small Bool lemmas.