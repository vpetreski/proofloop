```antt
from challenge.Spec use Contract, Run, run, decode, Canonical
from Prim.Native.Nat use suc, zero, ℕ, ◌≤◌
from native.Bool use eqb, eqb-eq-true_iff, eqb-eq-false_iff
from native.List use replicate
from std.Bool use Bool, false, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌

-- Extend the head run when the new value equals its value, else start a new run.
pick : Bool → ℕ → ℕ → ℕ → List Run → List Run
pick true x y m rs = run y (suc m) ∷ rs
pick false x y m rs = run x (suc zero) ∷ run y m ∷ rs

push : ℕ → List Run → List Run
push x [] = run x (suc zero) ∷ []
push x (run y m ∷ rs) = pick (eqb x y) x y m rs

rle : List ℕ → List Run
rle [] = []
rle (x ∷ xs) = push x (rle xs)

one-le-suc : (n : ℕ) → 1 ≤ suc n
one-le-suc n = omega

-- ---- lossless

run-succ : (y m : ℕ) (rs : List Run) → decode (run y (suc m) ∷ rs) ≡ (y ∷ decode (run y m ∷ rs))
unfolding replicate
run-succ y m rs = refl

pick-true-decode : (x y m : ℕ) (rs : List Run) → x ≡ y →
    decode (run y (suc m) ∷ rs) ≡ (x ∷ decode (run y m ∷ rs))
pick-true-decode x y m rs p =
    subst (λ (z : ℕ). decode (run y (suc m) ∷ rs) ≡ (z ∷ decode (run y m ∷ rs))) (sym p) (run-succ y m rs)

pick-decode : (x y m : ℕ) (rs : List Run) (b : Bool) → eqb x y ≡ b →
    decode (pick b x y m rs) ≡ (x ∷ decode (run y m ∷ rs))
unfolding pick replicate
pick-decode x y m rs true e = pick-true-decode x y m rs ((eqb-eq-true_iff x y).0 e)
pick-decode x y m rs false e = refl

push-decode : (x : ℕ) (r : List Run) → decode (push x r) ≡ (x ∷ decode r)
unfolding push replicate
push-decode x [] = refl
push-decode x (run y m ∷ rs) = pick-decode x y m rs (eqb x y) refl

lossless-aux : (xs : List ℕ) → decode (rle xs) ≡ xs
unfolding rle
lossless-aux [] = refl
lossless-aux (x ∷ xs) = push-decode x (rle xs) ∙ ap (λ (t : List ℕ). x ∷ t) (lossless-aux xs)

-- ---- canonical

bump-canonical : (y m : ℕ) (rs : List Run) →
    Canonical (run y m ∷ rs) → Canonical (run y (suc m) ∷ rs)
bump-canonical y m [] c = one-le-suc m
bump-canonical y m (run z k ∷ rs) c = (one-le-suc m, c.1, c.2)

pick-canonical : (x y m : ℕ) (rs : List Run) (b : Bool) → eqb x y ≡ b →
    Canonical (run y m ∷ rs) → Canonical (pick b x y m rs)
unfolding pick
pick-canonical x y m rs true e c = bump-canonical y m rs c
pick-canonical x y m rs false e c = (one-le-suc zero, (eqb-eq-false_iff x y).0 e, c)

push-canonical : (x : ℕ) (r : List Run) → Canonical r → Canonical (push x r)
unfolding push
push-canonical x [] c = one-le-suc zero
push-canonical x (run y m ∷ rs) c = pick-canonical x y m rs (eqb x y) refl c

canonical-aux : (xs : List ℕ) → Canonical (rle xs)
unfolding rle
canonical-aux [] = tt
canonical-aux (x ∷ xs) = push-canonical x (rle xs) (canonical-aux xs)

pub solution : Contract
solution = record { encode = rle; lossless = lossless-aux; canonical = canonical-aux }
```
I could not run the checker here, so this file is unverified. The encoder pushes each element onto the encoding of its tail, merging into the head run when the values are equal (decided by `eqb`). Losslessness and canonicity are proved by induction on the input, using `eqb-eq-true_iff` and `eqb-eq-false_iff`. The next check round will show whether the unfolding lines and projections hold.