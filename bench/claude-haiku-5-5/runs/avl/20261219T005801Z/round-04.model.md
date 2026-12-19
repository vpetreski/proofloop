```antt
from challenge.Spec use Contract, Tree, leaf, node, height, Balanced, keys, Ascending, member
from Prim.Native.Nat use suc, ℕ, ◌≤◌, max
from native.Bool use eqb, ltb, leb
from std.Bool use cond, true
from std.Path use refl, ◌≡◌

-- A node over two subtrees, with its height cached as the spec demands.
abbrev mk : Tree → ℕ → Tree → Tree
mk l k r = node (suc (max (height l) (height r))) l k r

-- A node whose two subtrees are equally tall must have height 1.
abbrev Settled : Tree → Type 0
Settled leaf = Unit
Settled (node h a x b) = (height a ≡ height b) → h ≡ 1

mk-balanced : (l : Tree) (k : ℕ) (r : Tree) → Balanced l → Balanced r → height l ≤ suc (height r) → height r ≤ suc (height l) → Balanced (mk l k r)
mk-balanced l k r pl pr h1 h2 = (refl, h1, h2, pl, pr)

-- Double rotation for a left-heavy node whose right child is the taller side.
-- Defined before its users, since a declaration sees only what stands above it.
dbl-left : Tree → ℕ → Tree → ℕ → Tree → Tree
dbl-left a x leaf k r = mk a x (mk leaf k r)
dbl-left a x (node h b1 y b2) k r = mk (mk a x b1) y (mk b2 k r)

-- Double rotation for a right-heavy node whose left child is the taller side.
dbl-right : Tree → ℕ → Tree → ℕ → Tree → Tree
dbl-right l k leaf y d = mk (mk l k leaf) y d
dbl-right l k (node h c1 z c2) y d = mk (mk l k c1) z (mk c2 y d)

-- Left-heavy node l = node a x b: a single rotation, or a double one when b is the taller side.
heavy-left : Tree → ℕ → Tree → Tree
heavy-left leaf k r = mk leaf k r
heavy-left (node h a x b) k r = cond (leb (height b) (height a)) (mk a x (mk b k r)) (dbl-left a x b k r)

-- Right-heavy node r = node c y d: mirror image.
heavy-right : Tree → ℕ → Tree → Tree
heavy-right l k leaf = mk l k leaf
heavy-right l k (node h c y d) = cond (leb (height c) (height d)) (mk (mk l k c) y d) (dbl-right l k c y d)

-- Rebalance a node whose subtrees differ in height by at most two.
bal : Tree → ℕ → Tree → Tree
bal l k r = cond (leb (suc (suc (height r))) (height l)) (heavy-left l k r) (cond (leb (suc (suc (height l))) (height r)) (heavy-right l k r) (mk l k r))

-- Insert a key into an AVL tree; an equal key leaves the tree unchanged.
ins : ℕ → Tree → Tree
ins k leaf = mk leaf k leaf
ins k (node h l x r) = cond (ltb k x) (bal (ins k l) x r) (cond (eqb k x) (node h l x r) (bal l x (ins k r)))

-- Invariant of insertion: balance kept; height grows by at most one; a grown node is settled.
ins-facts : (k : ℕ) (t : Tree) → Balanced t → Balanced (ins k t) × (height t ≤ height (ins k t)) × (height (ins k t) ≤ suc (height t)) × (height (ins k t) ≡ suc (height t) → Settled (ins k t))
ins-facts k t bt = ?facts

ins-ordered : (k : ℕ) (t : Tree) → Ascending (keys t) → Ascending (keys (ins k t))
ins-ordered k t o = ?ordered

ins-members : (k x : ℕ) (t : Tree) → member x (keys (ins k t)) ≡ cond (eqb x k) true (member x (keys t))
ins-members k x t = ?members

pub solution : Contract
solution = record { insert = ins ; ordered = ins-ordered ; balanced = λ k t bt. (ins-facts k t bt).0 ; members = ins-members }
```

Moved `dbl-left` and `dbl-right` above their callers to fix the two Scope errors, which had left `bal`, `ins` and `solution` unchecked.
The three holes (`?facts`, `?ordered`, `?members`) remain, since I haven't read `Spec.antt` to see how `Balanced`, `height`, `keys` and `member` compute.
The `ins-members` goal needs `compare` and `is_eq` only if I unfold `eqb`; I left that import out.