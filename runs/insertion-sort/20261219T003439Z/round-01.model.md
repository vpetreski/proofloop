I can't run the checker from here, so this answer hasn't been checked by the kernel yet. Your next round will show whether it accepts it.

```antt
from Prim.Native.Nat use suc, zero, ℕ, ◌<◌, ◌≤◌
from native.Bool use eqb, leb, leb-eq-false_iff, leb-eq-true_iff
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, refl, subst, sym, ◌∙◌, ◌≡◌
from challenge.Spec use Contract, Sorted, count

bsplit : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
bsplit true = inl refl
bsplit false = inr refl

abbrev ins-step : ℕ → ℕ → List ℕ → List ℕ → Bool → List ℕ
ins-step x y ys r true = x ∷ y ∷ ys
ins-step x y ys r false = y ∷ r

insert : ℕ → List ℕ → List ℕ
insert x [] = x ∷ []
insert x (y ∷ ys) = ins-step x y ys (insert x ys) (leb x y)

isort : List ℕ → List ℕ
isort [] = []
isort (x ∷ xs) = insert x (isort xs)

insert-nil : (x : ℕ) → insert x [] ≡ x ∷ []
unfolding insert
insert-nil x = refl

insert-t : (x y : ℕ) (ys : List ℕ) → leb x y ≡ true → insert x (y ∷ ys) ≡ x ∷ y ∷ ys
unfolding insert
insert-t x y ys e = ap (ins-step x y ys (insert x ys)) e

insert-f : (x y : ℕ) (ys : List ℕ) → leb x y ≡ false → insert x (y ∷ ys) ≡ y ∷ insert x ys
unfolding insert
insert-f x y ys e = ap (ins-step x y ys (insert x ys)) e

leb-t : (x y : ℕ) → leb x y ≡ true → x ≤ y
leb-t x y e = (leb-eq-true_iff x y).0 e

leb-f : (x y : ℕ) → leb x y ≡ false → y ≤ x
leb-f x y e = omega ((leb-eq-false_iff x y).0 e)

abbrev SC : ℕ → List ℕ → Type 0
SC y l = Sorted (y ∷ l)

ins-cons : (x y : ℕ) (l : List ℕ) → Sorted (y ∷ l) → y ≤ x → Sorted (y ∷ insert x l)
ins-cons x y [] h hle = subst (SC y) (sym (insert-nil x)) (hle, tt)
ins-cons x y (z ∷ zs) h hle = elim (bsplit (leb x z)) [
  | inl e ↦ subst (SC y) (sym (insert-t x z zs e)) (hle, (leb-t x z e, h.1))
  | inr e ↦ subst (SC y) (sym (insert-f x z zs e)) (h.0, ins-cons x z zs h.1 (leb-f x z e))
]

insert-sorted : (x : ℕ) (l : List ℕ) → Sorted l → Sorted (insert x l)
insert-sorted x [] h = subst Sorted (sym (insert-nil x)) tt
insert-sorted x (y ∷ ys) h = elim (bsplit (leb x y)) [
  | inl e ↦ subst Sorted (sym (insert-t x y ys e)) (leb-t x y e, h)
  | inr e ↦ subst Sorted (sym (insert-f x y ys e)) (ins-cons x y ys h (leb-f x y e))
]

isort-sorted : (xs : List ℕ) → Sorted (isort xs)
unfolding isort
isort-sorted [] = tt
isort-sorted (x ∷ xs) = insert-sorted x (isort xs) (isort-sorted xs)

swap : (a b : Bool) (c : ℕ) → cond a (suc (cond b (suc c) c)) (cond b (suc c) c) ≡ cond b (suc (cond a (suc c) c)) (cond a (suc c) c)
swap true true c = refl
swap true false c = refl
swap false true c = refl
swap false false c = refl

abbrev step : ℕ → ℕ → ℕ → ℕ
step n y c = cond (eqb n y) (suc c) c

count-insert : (n x : ℕ) (l : List ℕ) → count n (insert x l) ≡ count n (x ∷ l)
count-insert n x [] = ap (count n) (insert-nil x)
count-insert n x (y ∷ ys) = elim (bsplit (leb x y)) [
  | inl e ↦ ap (count n) (insert-t x y ys e)
  | inr e ↦ ap (count n) (insert-f x y ys e) ∙ (ap (step n y) (count-insert n x ys) ∙ swap (eqb n y) (eqb n x) (count n ys))
]

isort-count : (xs : List ℕ) (n : ℕ) → count n (isort xs) ≡ count n xs
unfolding isort
isort-count [] n = refl
isort-count (x ∷ xs) n = count-insert n x (isort xs) ∙ ap (step n x) (isort-count xs n)

pub solution : Contract
solution = record { sort = isort; sorted = isort-sorted; same = isort-count }
```

The sort is insertion sort. `insert` branches through a Bool helper, `ins-step`, so `ap` on `leb x y ≡ true` or `≡ false` gives exact equations for each branch.
The sorted proof moves goals along those equations with `subst`, using a named motive `SC`. The `leb` facts come from `leb-eq-true_iff` and `leb-eq-false_iff` in `native.Bool`.
For counting, `count-insert` uses the same branch equations and a 4-case `swap` lemma that reorders two `cond`s.
The file has no holes and no axioms.