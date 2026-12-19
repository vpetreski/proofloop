I'm submitting the first full version: a Brzozowski-derivative matcher with both proofs. There may be small syntax slips, which the checker will report.

```antt
from challenge.Spec use
    Contract, Matches, Regex, alt, empty, m-empty, m-left, m-more, m-none, m-right, m-seq,
    m-sym, nothing, seq, star, sym
from Prim.Native.Nat use ℕ
from native.Bool use eqb, eqb-eq-true_iff
from std.Bool use Bool, cond, false, false≢true, true
from std.List use
    List, [], cons≢nil, head-eq_of_cons-eq, nil≢cons, tail-eq_of_cons-eq, ◌++◌, ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, refl, subst, sym as psym, ◌≡◌

-- Boolean helpers on `cond`, which computes.
or-l : (a b : Bool) → a ≡ true → cond a true b ≡ true
or-l true b e = refl
or-l false b e = absurd (false≢true e)

or-r : (a b : Bool) → b ≡ true → cond a true b ≡ true
or-r true b e = refl
or-r false b e = e

or-inv : (a b : Bool) → cond a true b ≡ true → (a ≡ true) ⊎ (b ≡ true)
or-inv true b e = inl refl
or-inv false b e = inr e

and-intro : (a b : Bool) → a ≡ true → b ≡ true → cond a b false ≡ true
and-intro true b e f = f
and-intro false b e f = absurd (false≢true e)

and-inv : (a b : Bool) → cond a b false ≡ true → (a ≡ true) × (b ≡ true)
and-inv true b e = (refl, e)
and-inv false b e = absurd (false≢true e)

-- The matcher: Brzozowski derivatives.
nullable : Regex → Bool
nullable nothing = false
nullable empty = true
nullable (sym d) = false
nullable (alt r s) = cond (nullable r) true (nullable s)
nullable (seq r s) = cond (nullable r) (nullable s) false
nullable (star r) = true

deriv : ℕ → Regex → Regex
deriv c nothing = nothing
deriv c empty = nothing
deriv c (sym d) = cond (eqb c d) empty nothing
deriv c (alt r s) = alt (deriv c r) (deriv c s)
deriv c (seq r s) = alt (seq (deriv c r) s) (cond (nullable r) (deriv c s) nothing)
deriv c (star r) = seq (deriv c r) (star r)

derivs : List ℕ → Regex → Regex
derivs [] r = r
derivs (c ∷ w) r = derivs w (deriv c r)

run : Regex → List ℕ → Bool
run r w = nullable (derivs w r)

-- Inversions.
inv-nothing : {w : List ℕ} → Matches nothing w → ⊥
inv-nothing = elim [ ]

inv-empty : {w : List ℕ} → Matches empty w → w ≡ []
inv-empty m-empty = refl

inv-alt : {a b : Regex} {w : List ℕ} → Matches (alt a b) w → Matches a w ⊎ Matches b w
inv-alt (m-left x y v m) = inl m
inv-alt (m-right x y v m) = inr m

inv-seq :
    {a b : Regex} {w : List ℕ} → Matches (seq a b) w →
    (u : List ℕ) × (v : List ℕ) × (w ≡ u ++ v) × Matches a u × Matches b v
inv-seq (m-seq x y u v mu mv) = (u, v, refl, mu, mv)

pick-inv : (b : Bool) (x : Regex) (w : List ℕ) → Matches (cond b x nothing) w → (b ≡ true) × Matches x w
pick-inv true x w m = (refl, m)
pick-inv false x w m = absurd (inv-nothing m)

-- List splits.
split-nil : (u v : List ℕ) → u ++ v ≡ [] → (u ≡ []) × (v ≡ [])
unfolding ◌++◌
split-nil [] v e = (refl, e)
split-nil (a ∷ u) v e = absurd (cons≢nil e)

split-cons :
    (u v : List ℕ) (c : ℕ) (w : List ℕ) → u ++ v ≡ c ∷ w →
    ((u ≡ []) × (v ≡ c ∷ w)) ⊎ ((t : List ℕ) × (u ≡ c ∷ t) × (w ≡ t ++ v))
unfolding ◌++◌
split-cons [] v c w e = inl (refl, e)
split-cons (a ∷ u) v c w e =
    inr (u, ap (λ (x : ℕ). x ∷ u) (head-eq_of_cons-eq e), psym (tail-eq_of_cons-eq e))

-- Nullability.
nullable-sound : (r : Regex) → nullable r ≡ true → Matches r []
unfolding nullable ◌++◌
nullable-sound nothing e = absurd (false≢true e)
nullable-sound empty e = m-empty
nullable-sound (sym d) e = absurd (false≢true e)
nullable-sound (alt r s) e =
    elim (or-inv (nullable r) (nullable s) e)
      [ inl h ↦ m-left r s [] (nullable-sound r h)
      | inr h ↦ m-right r s [] (nullable-sound s h) ]
nullable-sound (seq r s) e =
    let q = and-inv (nullable r) (nullable s) e in
    m-seq r s [] [] (nullable-sound r q.0) (nullable-sound s q.1)
nullable-sound (star r) e = m-none r

nullable-complete : {r : Regex} {w : List ℕ} → Matches r w → w ≡ [] → nullable r ≡ true
unfolding nullable
nullable-complete m-empty e = refl
nullable-complete (m-sym c) e = absurd (cons≢nil e)
nullable-complete (m-left r s w m) e = or-l (nullable r) (nullable s) (nullable-complete m e)
nullable-complete (m-right r s w m) e = or-r (nullable r) (nullable s) (nullable-complete m e)
nullable-complete (m-seq r s u v mr ms) e =
    let q = split-nil u v e in
    and-intro (nullable r) (nullable s) (nullable-complete mr q.0) (nullable-complete ms q.1)
nullable-complete (m-none r) e = refl
nullable-complete (m-more r u v mu mv) e = refl

-- Derivatives.
deriv-sound : (c : ℕ) (r : Regex) (w : List ℕ) → Matches (deriv c r) w → Matches r (c ∷ w)
unfolding deriv ◌++◌
deriv-sound c nothing w m = absurd (inv-nothing m)
deriv-sound c empty w m = absurd (inv-nothing m)
deriv-sound c (sym d) w m =
    let q = pick-inv (eqb c d) empty w m in
    subst (λ (x : ℕ). Matches (sym d) (x ∷ w)) (psym ((eqb-eq-true_iff c d).0 q.0))
      (subst (λ (y : List ℕ). Matches (sym d) (d ∷ y)) (psym (inv-empty q.1)) (m-sym d))
deriv-sound c (alt r s) w m =
    elim (inv-alt m)
      [ inl h ↦ m-left r s (c ∷ w) (deriv-sound c r w h)
      | inr h ↦ m-right r s (c ∷ w) (deriv-sound c s w h) ]
deriv-sound c (seq r s) w m =
    elim (inv-alt m)
      [ inl h ↦
          let p = inv-seq h in
          subst (λ (y : List ℕ). Matches (seq r s) (c ∷ y)) (psym p.2)
            (m-seq r s (c ∷ p.0) p.1 (deriv-sound c r p.0 p.3) p.4)
      | inr h ↦
          let q = pick-inv (nullable r) (deriv c s) w h in
          m-seq r s [] (c ∷ w) (nullable-sound r q.0) (deriv-sound c s w q.1) ]
deriv-sound c (star r) w m =
    let p = inv-seq m in
    subst (λ (y : List ℕ). Matches (star r) (c ∷ y)) (psym p.2)
      (m-more r (c ∷ p.0) p.1 (deriv-sound c r p.0 p.3) p.4)

deriv-complete :
    {r : Regex} {x : List ℕ} → Matches r x → (c : ℕ) (w : List ℕ) → x ≡ c ∷ w →
    Matches (deriv c r) w
unfolding deriv
deriv-complete m-empty c w e = absurd (nil≢cons e)
deriv-complete (m-sym d) c w e =
    subst (λ (y : List ℕ). Matches (deriv c (sym d)) y) (tail-eq_of_cons-eq e)
      (subst (λ (b : Bool). Matches (cond b empty nothing) [])
        (psym ((eqb-eq-true_iff c d).1 (psym (head-eq_of_cons-eq e)))) m-empty)
deriv-complete (m-left r s v m) c w e =
    m-left (deriv c r) (deriv c s) w (deriv-complete m c w e)
deriv-complete (m-right r s v m) c w e =
    m-right (deriv c r) (deriv c s) w (deriv-complete m c w e)
deriv-complete (m-seq r s u v mr ms) c w e =
    elim (split-cons u v c w e)
      [ inl h ↦
          m-right (seq (deriv c r) s) (cond (nullable r) (deriv c s) nothing) w
            (subst (λ (b : Bool). Matches (cond b (deriv c s) nothing) w)
              (psym (nullable-complete mr h.0)) (deriv-complete ms c w h.1))
      | inr h ↦
          m-left (seq (deriv c r) s) (cond (nullable r) (deriv c s) nothing) w
            (subst (λ (y : List ℕ). Matches (seq (deriv c r) s) y) (psym h.2)
              (m-seq (deriv c r) s h.0 v (deriv-complete mr c h.0 h.1) ms)) ]
deriv-complete (m-none r) c w e = absurd (nil≢cons e)
deriv-complete (m-more r u v mu mv) c w e =
    elim (split-cons u v c w e)
      [ inl h ↦ deriv-complete mv c w h.1
      | inr h ↦
          subst (λ (y : List ℕ). Matches (seq (deriv c r) (star r)) y) (psym h.2)
            (m-seq (deriv c r) (star r) h.0 v (deriv-complete mu c h.0 h.1) mv) ]

-- Whole words.
msound : (w : List ℕ) (r : Regex) → nullable (derivs w r) ≡ true → Matches r w
unfolding derivs
msound [] r e = nullable-sound r e
msound (c ∷ w) r e = deriv-sound c r w (msound w (deriv c r) e)

mcomplete : (w : List ℕ) (r : Regex) → Matches r w → nullable (derivs w r) ≡ true
unfolding derivs
mcomplete [] r m = nullable-complete m refl
mcomplete (c ∷ w) r m = mcomplete w (deriv c r) (deriv-complete m c w refl)

run-sound : (r : Regex) (w : List ℕ) → run r w ≡ true → Matches r w
unfolding run
run-sound r w e = msound w r e

run-complete : (r : Regex) (w : List ℕ) → Matches r w → run r w ≡ true
unfolding run
run-complete r w m = mcomplete w r m

pub solution : Contract
solution = record { matches = run; sound = run-sound; complete = run-complete }
```

This is a first version and nothing has been checked yet. I could not run the checker from here, so the next round's output is the first verdict.

- **Matcher:** `run r w` takes the Brzozowski derivative of `r` by each symbol of `w`, then tests whether what is left accepts the empty word. Recursion is structural only, so it always terminates.
- **Soundness:** induction on `r`, taking the derivation apart with small inversion lemmas (`inv-alt`, `inv-seq`, …).
- **Completeness:** induction on the `Matches` derivation, carrying an equation for the word's index.
- **Likely failures:** `inv-nothing = elim [ ]` (a function with no cases) and the multi-line layout of the `elim` cases. If either is refused, the fixes are an `elim m [ ]` clause and single-line cases.