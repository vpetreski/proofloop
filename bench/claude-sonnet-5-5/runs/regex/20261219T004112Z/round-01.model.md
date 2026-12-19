```antt
from Prim.Native.Nat use ℕ
from challenge.Spec use Contract, Matches, Regex, alt, empty, m-empty, m-left, m-more, m-none, m-right, m-seq, m-sym, nothing, seq, star, sym
from native.Bool use eqb, eqb-eq-true_iff
from std.Bool use Bool, false, false≢true, true
from std.List use List, [], ◌++◌, ◌∷◌, head-eq_of_cons-eq, tail-eq_of_cons-eq
from std.Path use ap, refl, subst, subst⁻¹, ◌≡◌

-- Boolean helpers, by clauses
orb : Bool → Bool → Bool
orb true y = true
orb false y = y

andb : Bool → Bool → Bool
andb true y = y
andb false y = false

gate : Bool → Regex → Regex
gate true r = r
gate false r = nothing

-- Brzozowski derivatives
nullable : Regex → Bool
nullable nothing = false
nullable empty = true
nullable (sym c) = false
nullable (alt r s) = orb (nullable r) (nullable s)
nullable (seq r s) = andb (nullable r) (nullable s)
nullable (star r) = true

deriv : Regex → ℕ → Regex
deriv nothing c = nothing
deriv empty c = nothing
deriv (sym d) c = gate (eqb d c) empty
deriv (alt r s) c = alt (deriv r c) (deriv s c)
deriv (seq r s) c = alt (seq (deriv r c) s) (gate (nullable r) (deriv s c))
deriv (star r) c = seq (deriv r c) (star r)

rmatch : Regex → List ℕ → Bool
rmatch r [] = nullable r
rmatch r (c ∷ w) = rmatch (deriv r c) w

-- Small facts about lists
isnil : List ℕ → Bool
isnil [] = true
isnil (x ∷ xs) = false

isnon : List ℕ → Bool
isnon [] = false
isnon (x ∷ xs) = true

nil-cons : (c : ℕ) (w : List ℕ) → [] ≡ c ∷ w → ⊥
unfolding isnon
nil-cons c w e = false≢true (ap isnon e)

cons-nil : (c : ℕ) (w : List ℕ) → c ∷ w ≡ [] → ⊥
unfolding isnil
cons-nil c w e = false≢true (ap isnil e)

nil-app : (v : List ℕ) → [] ++ v ≡ v
unfolding ◌++◌
nil-app v = refl

cons-app : (x : ℕ) (u v : List ℕ) → (x ∷ u) ++ v ≡ x ∷ (u ++ v)
unfolding ◌++◌
cons-app x u v = refl

cons-head : (x c : ℕ) (u : List ℕ) → x ≡ c → x ∷ u ≡ c ∷ u
cons-head x c u h = subst (λ (z : ℕ). x ∷ u ≡ z ∷ u) h refl

mcast : (r : Regex) (x y : List ℕ) → x ≡ y → Matches r x → Matches r y
mcast r x y e m = subst (λ (z : List ℕ). Matches r z) e m

cons-inv : (x c : ℕ) (u v w : List ℕ) → (x ∷ u) ++ v ≡ c ∷ w → (x ≡ c) × (u ++ v ≡ w)
cons-inv x c u v w e =
    let e1 : x ∷ (u ++ v) ≡ c ∷ w = subst (λ (z : List ℕ). z ≡ c ∷ w) (cons-app x u v) e in
    (head-eq_of_cons-eq e1, tail-eq_of_cons-eq e1)

app-nil : (u v : List ℕ) → u ++ v ≡ [] → (u ≡ []) × (v ≡ [])
app-nil [] v e = (refl, subst (λ (z : List ℕ). z ≡ []) (nil-app v) e)
app-nil (x ∷ u) v e =
    absurd (cons-nil x (u ++ v) (subst (λ (z : List ℕ). z ≡ []) (cons-app x u v) e))

-- Small facts about Bool
orb-l : (x y : Bool) → x ≡ true → orb x y ≡ true
unfolding orb
orb-l true y e = refl
orb-l false y e = absurd (false≢true e)

orb-r : (x y : Bool) → y ≡ true → orb x y ≡ true
unfolding orb
orb-r true y e = refl
orb-r false y e = e

orb-case : {C : Type 0} (x y : Bool) → orb x y ≡ true → (x ≡ true → C) → (y ≡ true → C) → C
unfolding orb
orb-case true y e k1 k2 = k1 refl
orb-case false y e k1 k2 = k2 e

andb-intro : (x y : Bool) → x ≡ true → y ≡ true → andb x y ≡ true
unfolding andb
andb-intro true y ex ey = ey
andb-intro false y ex ey = absurd (false≢true ex)

andb-case : {C : Type 0} (x y : Bool) → andb x y ≡ true → (x ≡ true → y ≡ true → C) → C
unfolding andb
andb-case true y e k = k refl e
andb-case false y e k = absurd (false≢true e)

-- Inversions
no-nothing : (w : List ℕ) → Matches nothing w → ⊥
no-nothing w m = elim m [ ]

empty-inv : (w : List ℕ) → Matches empty w → w ≡ []
empty-inv w m-empty = refl

alt-inv : {C : Type 0} (a b : Regex) (w : List ℕ) → Matches (alt a b) w
    → (Matches a w → C) → (Matches b w → C) → C
alt-inv a b w (m-left x y z p) k1 k2 = k1 p
alt-inv a b w (m-right x y z p) k1 k2 = k2 p

seq-inv : (a b : Regex) (w : List ℕ) (P : List ℕ → Type 0) → Matches (seq a b) w
    → ((u v : List ℕ) → Matches a u → Matches b v → P (u ++ v)) → P w
seq-inv a b w P (m-seq x y u v p q) k = k u v p q

gate-sound : (b : Bool) (r : Regex) (w : List ℕ) → Matches (gate b r) w → (b ≡ true) × Matches r w
unfolding gate
gate-sound true r w m = (refl, m)
gate-sound false r w m = absurd (no-nothing w m)

gate-complete : (b : Bool) (r : Regex) (w : List ℕ) → b ≡ true → Matches r w → Matches (gate b r) w
unfolding gate
gate-complete true r w e m = m
gate-complete false r w e m = absurd (false≢true e)

-- nullable
nullable-sound : (r : Regex) → nullable r ≡ true → Matches r []
unfolding nullable
nullable-sound nothing e = absurd (false≢true e)
nullable-sound empty e = m-empty
nullable-sound (sym c) e = absurd (false≢true e)
nullable-sound (alt a b) e =
    orb-case (nullable a) (nullable b) e
      (λ h. m-left a b [] (nullable-sound a h))
      (λ h. m-right a b [] (nullable-sound b h))
nullable-sound (seq a b) e =
    andb-case (nullable a) (nullable b) e
      (λ h1 h2. mcast (seq a b) ([] ++ []) [] (nil-app [])
          (m-seq a b [] [] (nullable-sound a h1) (nullable-sound b h2)))
nullable-sound (star a) e = m-none a

nullable-complete : (r : Regex) (x : List ℕ) → Matches r x → x ≡ [] → nullable r ≡ true
unfolding nullable
nullable-complete r x m-empty e = refl
nullable-complete r x (m-sym d) e = absurd (cons-nil d [] e)
nullable-complete r x (m-left a b y p) e =
    orb-l (nullable a) (nullable b) (nullable-complete a _ p e)
nullable-complete r x (m-right a b y p) e =
    orb-r (nullable a) (nullable b) (nullable-complete b _ p e)
nullable-complete r x (m-seq a b u v pa pb) e =
    andb-intro (nullable a) (nullable b)
      (nullable-complete a u pa (app-nil u v e).0)
      (nullable-complete b v pb (app-nil u v e).1)
nullable-complete r x (m-none a) e = refl
nullable-complete r x (m-more a u v pa ps) e = refl

-- derivative: soundness
sym-from : (d c : ℕ) (w : List ℕ) → d ≡ c → w ≡ [] → Matches (sym d) (c ∷ w)
sym-from d c w e1 e2 =
    subst⁻¹ (λ (x : ℕ). Matches (sym x) (c ∷ w)) e1
      (subst⁻¹ (λ (y : List ℕ). Matches (sym c) (c ∷ y)) e2 (m-sym c))

sym-sound : (d c : ℕ) (w : List ℕ) → Matches (gate (eqb d c) empty) w → Matches (sym d) (c ∷ w)
sym-sound d c w m =
    sym-from d c w ((eqb-eq-true_iff d c).0 (gate-sound (eqb d c) empty w m).0)
      (empty-inv w (gate-sound (eqb d c) empty w m).1)

deriv-sound : (r : Regex) (c : ℕ) (w : List ℕ) → Matches (deriv r c) w → Matches r (c ∷ w)
unfolding deriv
deriv-sound nothing c w m = absurd (no-nothing w m)
deriv-sound empty c w m = absurd (no-nothing w m)
deriv-sound (sym d) c w m = sym-sound d c w m
deriv-sound (alt a b) c w m =
    alt-inv (deriv a c) (deriv b c) w m
      (λ p. m-left a b (c ∷ w) (deriv-sound a c w p))
      (λ p. m-right a b (c ∷ w) (deriv-sound b c w p))
deriv-sound (seq a b) c w m =
    alt-inv (seq (deriv a c) b) (gate (nullable a) (deriv b c)) w m
      (λ p. seq-inv (deriv a c) b w (λ (x : List ℕ). Matches (seq a b) (c ∷ x)) p
          (λ u v pa pb. mcast (seq a b) ((c ∷ u) ++ v) (c ∷ (u ++ v)) (cons-app c u v)
              (m-seq a b (c ∷ u) v (deriv-sound a c u pa) pb)))
      (λ p. mcast (seq a b) ([] ++ (c ∷ w)) (c ∷ w) (nil-app (c ∷ w))
          (m-seq a b [] (c ∷ w)
            (nullable-sound a (gate-sound (nullable a) (deriv b c) w p).0)
            (deriv-sound b c w (gate-sound (nullable a) (deriv b c) w p).1)))
deriv-sound (star a) c w m =
    seq-inv (deriv a c) (star a) w (λ (x : List ℕ). Matches (star a) (c ∷ x)) m
      (λ u v pa ps. mcast (star a) ((c ∷ u) ++ v) (c ∷ (u ++ v)) (cons-app c u v)
          (m-more a (c ∷ u) v (deriv-sound a c u pa) ps))

-- derivative: completeness
seq-case : (a b : Regex) (c : ℕ) (w : List ℕ) (u v : List ℕ) → Matches a u → Matches b v
    → u ++ v ≡ c ∷ w
    → ((c2 : ℕ) (w2 : List ℕ) → u ≡ c2 ∷ w2 → Matches (deriv a c2) w2)
    → ((c2 : ℕ) (w2 : List ℕ) → v ≡ c2 ∷ w2 → Matches (deriv b c2) w2)
    → Matches (deriv (seq a b) c) w
unfolding deriv
seq-case a b c w [] v pa pb e iha ihb =
    m-right (seq (deriv a c) b) (gate (nullable a) (deriv b c)) w
      (gate-complete (nullable a) (deriv b c) w (nullable-complete a [] pa refl)
        (ihb c w (subst (λ (z : List ℕ). z ≡ c ∷ w) (nil-app v) e)))
seq-case a b c w (x ∷ u2) v pa pb e iha ihb =
    let ci : (x ≡ c) × (u2 ++ v ≡ w) = cons-inv x c u2 v w e in
    m-left (seq (deriv a c) b) (gate (nullable a) (deriv b c)) w
      (mcast (seq (deriv a c) b) (u2 ++ v) w ci.1
        (m-seq (deriv a c) b u2 v (iha c u2 (cons-head x c u2 ci.0)) pb))

more-case : (a : Regex) (c : ℕ) (w : List ℕ) (u v : List ℕ) → Matches a u → Matches (star a) v
    → u ++ v ≡ c ∷ w
    → ((c2 : ℕ) (w2 : List ℕ) → u ≡ c2 ∷ w2 → Matches (deriv a c2) w2)
    → ((c2 : ℕ) (w2 : List ℕ) → v ≡ c2 ∷ w2 → Matches (deriv (star a) c2) w2)
    → Matches (deriv (star a) c) w
unfolding deriv
more-case a c w [] v pa ps e iha ihs =
    ihs c w (subst (λ (z : List ℕ). z ≡ c ∷ w) (nil-app v) e)
more-case a c w (x ∷ u2) v pa ps e iha ihs =
    let ci : (x ≡ c) × (u2 ++ v ≡ w) = cons-inv x c u2 v w e in
    mcast (seq (deriv a c) (star a)) (u2 ++ v) w ci.1
      (m-seq (deriv a c) (star a) u2 v (iha c u2 (cons-head x c u2 ci.0)) ps)

deriv-complete : (r : Regex) (x : List ℕ) → Matches r x → (c : ℕ) (w : List ℕ) → x ≡ c ∷ w
    → Matches (deriv r c) w
unfolding deriv
deriv-complete r x m-empty c w e = absurd (nil-cons c w e)
deriv-complete r x (m-sym d) c w e =
    gate-complete (eqb d c) empty w ((eqb-eq-true_iff d c).1 (head-eq_of_cons-eq e))
      (mcast empty [] w (tail-eq_of_cons-eq e) m-empty)
deriv-complete r x (m-left a b y p) c w e =
    m-left (deriv a c) (deriv b c) w (deriv-complete a _ p c w e)
deriv-complete r x (m-right a b y p) c w e =
    m-right (deriv a c) (deriv b c) w (deriv-complete b _ p c w e)
deriv-complete r x (m-seq a b u v pa pb) c w e =
    seq-case a b c w u v pa pb e
      (λ c2 w2 e2. deriv-complete a u pa c2 w2 e2)
      (λ c2 w2 e2. deriv-complete b v pb c2 w2 e2)
deriv-complete r x (m-none a) c w e = absurd (nil-cons c w e)
deriv-complete r x (m-more a u v pa ps) c w e =
    more-case a c w u v pa ps e
      (λ c2 w2 e2. deriv-complete a u pa c2 w2 e2)
      (λ c2 w2 e2. deriv-complete (star a) v ps c2 w2 e2)

-- the matcher
rsound : (r : Regex) (w : List ℕ) → rmatch r w ≡ true → Matches r w
unfolding rmatch
rsound r [] e = nullable-sound r e
rsound r (c ∷ w) e = deriv-sound r c w (rsound (deriv r c) w e)

rcomplete : (r : Regex) (w : List ℕ) → Matches r w → rmatch r w ≡ true
unfolding rmatch
rcomplete r [] m = nullable-complete r [] m refl
rcomplete r (c ∷ w) m = rcomplete (deriv r c) w (deriv-complete r (c ∷ w) m c w refl)

pub solution : Contract
solution = record { matches = rmatch; sound = rsound; complete = rcomplete }
```

I haven't run this; there's no checker in this turn, so every `unfolding` line, pattern match and import is unverified. The matcher uses Brzozowski derivatives: `rmatch` recurses on the word, so it terminates. Soundness and completeness go through `nullable-sound`/`nullable-complete` and `deriv-sound`/`deriv-complete`. Completeness is by induction on the `Matches` proof, with the word equation `x ≡ c ∷ w` carried along. The riskiest parts are the index-clash cases written as `elim m [ ]` and the use of `unfolding ◌++◌`. I'll fix whatever the kernel reports next round.