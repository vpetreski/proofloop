```antt
from challenge.Spec use Contract, Sorted, count
from Prim.Native.Nat use suc, ℕ, ◌≤◌
from native.Bool use eqb, leb, leb-eq-true_iff, leb-eq-false_iff
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌∷◌
from std.Path use ap, refl, ◌∙◌, ◌≡◌

-- Insertion sort. `pick` takes the comparison's answer and the two results.
pick : Bool → ℕ → ℕ → List ℕ → List ℕ → List ℕ
pick true x y ys r = x ∷ y ∷ ys
pick false x y ys r = y ∷ r

ins : ℕ → List ℕ → List ℕ
unfolding pick
ins x [] = x ∷ []
ins x (y ∷ ys) = pick (leb x y) x y ys (ins x ys)

isort : List ℕ → List ℕ
isort [] = []
isort (x ∷ xs) = ins x (isort xs)

-- Ge w zs: every element of zs is at least w.
abbrev Ge : ℕ → List ℕ → Type 0
Ge w [] = Unit
Ge w (z ∷ zs) = (w ≤ z) × Ge w zs

ge-mono : (w v : ℕ) (zs : List ℕ) → w ≤ v → Ge v zs → Ge w zs
ge-mono w v [] h g = tt
ge-mono w v (z ∷ zs) h (k, g) = (omega, ge-mono w v zs h g)

pick-ge : (b : Bool) (w x y : ℕ) (ys r : List ℕ) → w ≤ x → w ≤ y → Ge w ys → Ge w r → Ge w (pick b x y ys r)
unfolding pick
pick-ge true w x y ys r h k g gr = (h, (k, g))
pick-ge false w x y ys r h k g gr = (k, gr)

ins-ge : (w x : ℕ) (ys : List ℕ) → w ≤ x → Ge w ys → Ge w (ins x ys)
unfolding ins
ins-ge w x [] h g = (h, tt)
ins-ge w x (y ∷ ys) h (k, g) = pick-ge (leb x y) w x y ys (ins x ys) h k g (ins-ge w x ys h g)

-- Splits the tail, so every Sorted shape it touches is concrete.
sorted-tail : (y : ℕ) (ys : List ℕ) → Sorted (y ∷ ys) → Sorted ys
sorted-tail y [] s = tt
sorted-tail y (z ∷ []) s = tt
sorted-tail y (z ∷ w ∷ ws) (h, s) = s

sorted-ge : (y : ℕ) (ys : List ℕ) → Sorted (y ∷ ys) → Ge y ys
sorted-ge y [] s = tt
sorted-ge y (z ∷ []) (h, s) = (h, tt)
sorted-ge y (z ∷ w ∷ ws) (h, s) = (h, ge-mono y z (w ∷ ws) h (sorted-ge z (w ∷ ws) s))

sorted-cons : (y : ℕ) (ys : List ℕ) → Ge y ys → Sorted ys → Sorted (y ∷ ys)
sorted-cons y [] g s = tt
sorted-cons y (z ∷ []) (h, g) s = (h, tt)
sorted-cons y (z ∷ w ∷ ws) (h, g) s = (h, s)

pick-sorted : (b : Bool) (x y : ℕ) (ys r : List ℕ) → ((b ≡ true) → (x ≤ y) × Sorted (y ∷ ys)) → ((b ≡ false) → Sorted (y ∷ r)) → Sorted (pick b x y ys r)
unfolding pick
pick-sorted true x y ys r f g = f refl
pick-sorted false x y ys r f g = g refl

sorted-ins : (x : ℕ) (ys : List ℕ) → Sorted ys → Sorted (ins x ys)
unfolding ins
sorted-ins x [] s = tt
sorted-ins x (y ∷ ys) s = pick-sorted (leb x y) x y ys (ins x ys) (λ e. ((leb-eq-true_iff x y).0 e, s)) (λ e. sorted-cons y (ins x ys) (ins-ge y x ys (omega only ((leb-eq-false_iff x y).0 e)) (sorted-ge y ys s)) (sorted-ins x ys (sorted-tail y ys s)))

sorted-isort : (xs : List ℕ) → Sorted (isort xs)
unfolding isort
sorted-isort [] = tt
sorted-isort (x ∷ xs) = sorted-ins x (isort xs) (sorted-isort xs)

swap-cond : (u v : Bool) (c : ℕ) → cond v (suc (cond u (suc c) c)) (cond u (suc c) c) ≡ cond u (suc (cond v (suc c) c)) (cond v (suc c) c)
swap-cond true true c = refl
swap-cond true false c = refl
swap-cond false true c = refl
swap-cond false false c = refl

pick-count : (b : Bool) (n x y : ℕ) (ys r : List ℕ) → count n r ≡ count n (x ∷ ys) → count n (pick b x y ys r) ≡ count n (x ∷ y ∷ ys)
unfolding pick
pick-count true n x y ys r e = refl
pick-count false n x y ys r e = ap (λ w. cond (eqb n y) (suc w) w) e ∙ swap-cond (eqb n x) (eqb n y) (count n ys)

count-ins : (n x : ℕ) (ys : List ℕ) → count n (ins x ys) ≡ count n (x ∷ ys)
unfolding ins
count-ins n x [] = refl
count-ins n x (y ∷ ys) = pick-count (leb x y) n x y ys (ins x ys) (count-ins n x ys)

same-sort : (xs : List ℕ) (n : ℕ) → count n (isort xs) ≡ count n xs
unfolding isort
same-sort [] n = refl
same-sort (x ∷ xs) n = count-ins n x (isort xs) ∙ ap (λ w. cond (eqb n x) (suc w) w) (same-sort xs n)

pub solution : Contract
solution = record { sort = isort; sorted = sorted-isort; same = same-sort }
```

I changed nothing in the spec. I could not run `antt check`: this session has only read and search tools, so the file is unchecked.
The library names (`leb-eq-true_iff`, `leb-eq-false_iff`, `cond`, `ap`, `◌∙◌`, `tt`, record syntax) I confirmed by reading the library sources. I did not confirm the `omega` hypothesis scoping inside clauses.
The Sorted lemmas split tails into `[]`, `[z]`, and `z ∷ w ∷ ws` because `Sorted` only reduces on a concrete tail.