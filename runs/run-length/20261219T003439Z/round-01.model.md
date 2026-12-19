Using `ℕ_discrete` to decide equality; `++` computes on cons. Here's the file.

```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌≤◌
from challenge.Spec use Canonical, Contract, Run, decode, run
from native.Decide use ℕ_discrete
from native.List use replicate
from std.List use List, [], ◌∷◌, ◌++◌
from std.Logic use ◌≢◌
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

-- Add one value to the front of an encoding, given the decision x = y.
pushd : (x y n : ℕ) → List Run → Dec (x ≡ y) → List Run
pushd x y n rs (yes e) = run y (suc n) ∷ rs
pushd x y n rs (no h) = run x 1 ∷ run y n ∷ rs

push : ℕ → List Run → List Run
push x [] = run x 1 ∷ []
push x (run y n ∷ rs) = pushd x y n rs (ℕ_discrete x y)

pub encode : List ℕ → List Run
encode [] = []
encode (x ∷ xs) = push x (encode xs)

decode-pushd : (x y n : ℕ) (rs : List Run) (d : Dec (x ≡ y)) →
    decode (pushd x y n rs d) ≡ x ∷ (replicate n y ++ decode rs)
unfolding pushd replicate
decode-pushd x y n rs (yes e) = ap (λ z. z ∷ (replicate n y ++ decode rs)) (sym e)
decode-pushd x y n rs (no h) = refl

decode-push : (x : ℕ) (r : List Run) → decode (push x r) ≡ x ∷ decode r
unfolding push replicate
decode-push x [] = refl
decode-push x (run y n ∷ rs) = decode-pushd x y n rs (ℕ_discrete x y)

pub lossless : (xs : List ℕ) → decode (encode xs) ≡ xs
unfolding encode
lossless [] = refl
lossless (x ∷ xs) = decode-push x (encode xs) ∙ ap (λ t. x ∷ t) (lossless xs)

canon-pushd : (x y n : ℕ) (rs : List Run) (d : Dec (x ≡ y)) →
    Canonical (run y n ∷ rs) → Canonical (pushd x y n rs d)
unfolding pushd
canon-pushd x y n [] (yes e) c = omega
canon-pushd x y n (run z m ∷ rs) (yes e) c = (omega, c.1, c.2)
canon-pushd x y n [] (no h) c = (omega, h, c)
canon-pushd x y n (run z m ∷ rs) (no h) c = (omega, h, c)

canon-push : (x : ℕ) (r : List Run) → Canonical r → Canonical (push x r)
unfolding push
canon-push x [] c = omega
canon-push x (run y n ∷ rs) c = canon-pushd x y n rs (ℕ_discrete x y) c

pub canonical : (xs : List ℕ) → Canonical (encode xs)
unfolding encode
canonical [] = tt
canonical (x ∷ xs) = canon-push x (encode xs) (canonical xs)

pub solution : Contract
solution = record { encode = encode; lossless = lossless; canonical = canonical }
```

I haven't run this through the checker yet, so I don't know if the kernel accepts it.
- `encode` adds one element at a time from the right. If the new value equals the first run's value, that run grows by one. Otherwise a new run of length 1 goes in front.
- `pushd` branches on a `Dec` value, so the proofs can match on `yes`/`no` without opening `ℕ_discrete`.
- `canon-pushd` keeps the canonical property: a new run has length 1 and a value different from its neighbour, and a run that grows still has length at least 1.
- Things I didn't confirm: that `Dec`, `yes` and `no` need no import (no library file I found imports them), and that the `Unit` value is called `tt`.