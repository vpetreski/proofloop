```antt
from Prim.Native.Nat use suc, ℕ, ◌≤◌
from challenge.Spec use Contract, Sorted, count
from native.Bool use eqb, leb, leb-eq-false_iff, leb-eq-true_iff
from std.Bool use Bool, cond, false, true
from std.List use List, [], ◌∷◌
from std.Path use ap, refl, ◌∙◌, ◌≡◌

insert : ℕ → List ℕ → List ℕ
insert n [] = n ∷ []
insert n (x ∷ xs) = cond (leb n x) (n ∷ x ∷ xs) (x ∷ insert n xs)

isort : List ℕ → List ℕ
isort [] = []
isort (x ∷ xs) = insert x (isort xs)

-- Sortedness

L-step : (x n y : ℕ) (ys : List ℕ) → Sorted (x ∷ y ∷ ys) → x ≤ n
  → (y ≤ n → Sorted (y ∷ insert n ys)) → (b : Bool) → leb n y ≡ b
  → Sorted (x ∷ cond b (n ∷ y ∷ ys) (y ∷ insert n ys))
L-step x n y ys s h ih true e = (h, ((leb-eq-true_iff n y).0 e, s.1))
L-step x n y ys s h ih false e = (s.0, ih (omega ((leb-eq-false_iff n y).0 e)))

L : (x n : ℕ) (xs : List ℕ) → Sorted (x ∷ xs) → x ≤ n → Sorted (x ∷ insert n xs)
unfolding insert
L x n [] s h = (h, tt)
L x n (y ∷ ys) s h = L-step x n y ys s h (L y n ys s.1) (leb n y) refl

insert-sorted-step : (n x : ℕ) (xs : List ℕ) → Sorted (x ∷ xs) → (b : Bool) → leb n x ≡ b
  → Sorted (cond b (n ∷ x ∷ xs) (x ∷ insert n xs))
insert-sorted-step n x xs s true e = ((leb-eq-true_iff n x).0 e, s)
insert-sorted-step n x xs s false e = L x n xs s (omega ((leb-eq-false_iff n x).0 e))

insert-sorted : (n : ℕ) (xs : List ℕ) → Sorted xs → Sorted (insert n xs)
unfolding insert
insert-sorted n [] s = tt
insert-sorted n (x ∷ xs) s = insert-sorted-step n x xs s (leb n x) refl

isort-sorted : (xs : List ℕ) → Sorted (isort xs)
unfolding isort
isort-sorted [] = tt
isort-sorted (x ∷ xs) = insert-sorted x (isort xs) (isort-sorted xs)

-- Counting

abbrev bump : Bool → ℕ → ℕ
bump a t = cond a (suc t) t

swap : (c : ℕ) (a b : Bool) → bump a (bump b c) ≡ bump b (bump a c)
swap c true true = refl
swap c true false = refl
swap c false true = refl
swap c false false = refl

count-insert-step : (k n x : ℕ) (xs : List ℕ)
  → count k (insert n xs) ≡ bump (eqb k n) (count k xs) → (b : Bool) → leb n x ≡ b
  → count k (cond b (n ∷ x ∷ xs) (x ∷ insert n xs)) ≡ bump (eqb k n) (count k (x ∷ xs))
count-insert-step k n x xs ih true e = refl
count-insert-step k n x xs ih false e =
  ap (bump (eqb k x)) ih ∙ swap (count k xs) (eqb k x) (eqb k n)

count-insert : (k n : ℕ) (xs : List ℕ) → count k (insert n xs) ≡ bump (eqb k n) (count k xs)
unfolding insert
count-insert k n [] = refl
count-insert k n (x ∷ xs) = count-insert-step k n x xs (count-insert k n xs) (leb n x) refl

count-isort : (k : ℕ) (xs : List ℕ) → count k (isort xs) ≡ count k xs
unfolding isort
count-isort k [] = refl
count-isort k (x ∷ xs) = count-insert k x (isort xs) ∙ ap (bump (eqb k x)) (count-isort k xs)

pub solution : Contract
solution = record { sort = isort; sorted = isort-sorted; same = λ xs n. count-isort n xs }
```

I wrote an insertion sort, `isort`, and proved both properties by induction. For sortedness, `L` handles inserting a value that is at least the head. `insert-sorted` builds on it. For counting, `count-insert` shows that inserting `n` bumps the count of `n` by one. `swap` is the small Bool lemma that closes the case where the head is skipped.

I had no checker in this session, so none of it has been run. The riskiest points are the nested-pair tuples against `Sorted` and `ap` with `bump`.