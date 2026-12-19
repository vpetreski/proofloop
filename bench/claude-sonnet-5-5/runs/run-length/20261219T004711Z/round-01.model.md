```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌≤◌
from challenge.Spec use Canonical, Contract, Run, decode, run
from native.Decide use ℕ_discrete
from native.List use replicate
from std.List use List, [], ◌++◌, ◌∷◌
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

-- Put x in front of an encoding whose first run is (y, m), given a decision on x ≡ y.
pushk : (x y m : ℕ) → List Run → Dec (x ≡ y) → List Run
pushk x y m rs (yes p) = run y (suc m) ∷ rs
pushk x y m rs (no q) = run x 1 ∷ run y m ∷ rs

push : ℕ → List Run → List Run
push x [] = run x 1 ∷ []
push x (run y m ∷ rs) = pushk x y m rs (ℕ_discrete x y)

enc : List ℕ → List Run
enc [] = []
enc (x ∷ xs) = push x (enc xs)

pushk-decode : (x y m : ℕ) (rs : List Run) (d : Dec (x ≡ y))
    → decode (pushk x y m rs d) ≡ x ∷ (replicate m y ++ decode rs)
unfolding pushk replicate
pushk-decode x y m rs (yes p) =
  ap (λ (z : ℕ). z ∷ (replicate m y ++ decode rs)) (sym p)
pushk-decode x y m rs (no q) = refl

push-decode : (x : ℕ) (rs : List Run) → decode (push x rs) ≡ x ∷ decode rs
unfolding push replicate
push-decode x [] = refl
push-decode x (run y m ∷ rs) = pushk-decode x y m rs (ℕ_discrete x y)

enc-decode : (xs : List ℕ) → decode (enc xs) ≡ xs
unfolding enc
enc-decode [] = refl
enc-decode (x ∷ xs) =
  push-decode x (enc xs) ∙ ap (λ (l : List ℕ). x ∷ l) (enc-decode xs)

pushk-canon : (x y m : ℕ) (rs : List Run) (d : Dec (x ≡ y))
    → Canonical (run y m ∷ rs) → Canonical (pushk x y m rs d)
unfolding pushk
pushk-canon x y m [] (yes p) c = omega
pushk-canon x y m (run z k ∷ rs) (yes p) c = (omega c.0, c.1, c.2)
pushk-canon x y m rs (no q) c = (omega, q, c)

push-canon : (x : ℕ) (rs : List Run) → Canonical rs → Canonical (push x rs)
unfolding push
push-canon x [] c = omega
push-canon x (run y m ∷ rs) c = pushk-canon x y m rs (ℕ_discrete x y) c

enc-canon : (xs : List ℕ) → Canonical (enc xs)
unfolding enc
enc-canon [] = tt
enc-canon (x ∷ xs) = push-canon x (enc xs) (enc-canon xs)

pub solution : Contract
solution = record { encode = enc; lossless = enc-decode; canonical = enc-canon }
```

I wrote `encode` as a right fold. Each element is pushed onto the encoding of the tail, and `pushk` either grows the head run or starts a new one. The split on `ℕ_discrete x y` gives the equality or inequality proof directly.

The proofs go by induction on the list: `push-decode` and `push-canon` each rest on the matching `pushk` lemma. I haven't run the checker. The uncertain points are whether `++` and `replicate 1 x` compute under `unfolding replicate`, whether `q : x ≢ y` fits the `no q` pattern, and the `record { … }` construction syntax. The next checker output will show which of these needs a fix.