I filled `ins-members` but left `ins-ordered` as a hole. The membership proof goes through a tree-level `memT`, so it needs no list-associativity lemmas. The ordering proof needs bound lemmas about `Ascending` that I haven't written. I could not run the checker, so this is unverified.

```antt
from challenge.Spec use Contract, Tree, leaf, node, height, Balanced, keys, Ascending, member
from Prim.Native.Nat use suc, ℕ, ◌<◌, ◌≤◌, max
from native.Bool use eqb, ltb, leb, leb-eq-true_iff, leb-eq-false_iff
from std.Bool use Bool, cond, true, false
from std.List use List, [], ◌∷◌, ◌++◌
from std.Logic use ◌≢◌
from std.Path use refl, ap, sym, ◌∙◌, ◌≡◌

-- A node over two subtrees, with its height cached as the spec demands.
abbrev mk : Tree → ℕ → Tree → Tree
mk l k r = node (suc (max (height l) (height r))) l k r

-- A node whose two subtrees are equally tall must have height 1.
abbrev Settled : Tree → Type 0
Settled leaf = Unit
Settled (node h a x b) = (height a ≡ height b) → h ≡ 1

-- What an insertion keeps: balance, height grows by at most one, a grown root is settled.
abbrev Fact : Tree → Tree → Type 0
Fact t u = Balanced u × (height t ≤ height u) × (height u ≤ suc (height t)) × (height u ≡ suc (height t) → Settled u)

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

-- An unchanged tree keeps the fact.
keep-fact : (t : Tree) → Balanced t → Fact t t
keep-fact t bt = (bt, omega, omega, λ e. absurd omega)

-- Either branch of a test keeps the fact. (`cond` is an abbrev: it unfolds on its own.)
cond-fact : (b : Bool) (t x y : Tree) → Fact t x → Fact t y → Fact t (cond b x y)
cond-fact true t x y fx fy = fx
cond-fact false t x y fx fy = fy

-- Computed heights of the constructors.
mk-h : (l : Tree) (k : ℕ) (r : Tree) → height (mk l k r) ≡ suc (max (height l) (height r))
mk-h l k r = refl

node-h : (h : ℕ) (l : Tree) (x : ℕ) (r : Tree) → height (node h l x r) ≡ h
node-h h l x r = refl

leaf-h : height leaf ≡ 0
leaf-h = refl

-- Projections of a balanced node.
bal-eq : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → Balanced (node k A y B) → k ≡ suc (max (height A) (height B))
bal-eq k A y B b = b.0

bal-le1 : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → Balanced (node k A y B) → height A ≤ suc (height B)
bal-le1 k A y B b = b.1

bal-le2 : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → Balanced (node k A y B) → height B ≤ suc (height A)
bal-le2 k A y B b = b.2

bal-L : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → Balanced (node k A y B) → Balanced A
bal-L k A y B b = b.3

bal-R : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → Balanced (node k A y B) → Balanced B
bal-R k A y B b = b.4

-- Split on a test: the goal P is a family over trees, and each branch gets the test's value.
cond-split : (b : Bool) (x y : Tree) (P : Tree → Type 0) → (b ≡ true → P x) → (b ≡ false → P y) → P (cond b x y)
cond-split true x y P px py = px refl
cond-split false x y P px py = py refl

-- A balanced tree of the same height as the node keeps the fact.
fact-same : (h : ℕ) (l : Tree) (k : ℕ) (r R : Tree) → Balanced R → height R ≡ h → Fact (node h l k r) R
fact-same h l k r R bR e = (bR, omega (node-h h l k r), omega (node-h h l k r), λ f. absurd (omega (node-h h l k r)))

-- Rebuilding with a grown left child: the new root is never settled at height suc h.
mk-fact : (h : ℕ) (l u r : Tree) (x : ℕ) → height l ≤ height u → height u ≤ suc (height l) → height u ≤ suc (height r) → height r ≤ suc (height u) → Balanced u → Balanced r → h ≡ suc (max (height l) (height r)) → Fact (node h l x r) (mk u x r)
mk-fact h l u r x f1 f2 f3 f4 bu br eh = (mk-balanced u x r bu br f3 f4, omega (mk-h u x r, node-h h l x r), omega (mk-h u x r, node-h h l x r), λ f q. absurd (omega (mk-h u x r, node-h h l x r)))

-- Rebuilding with a grown right child.
mk-fact-R : (h : ℕ) (l : Tree) (x : ℕ) (r u : Tree) → height r ≤ height u → height u ≤ suc (height r) → height u ≤ suc (height l) → height l ≤ suc (height u) → Balanced l → Balanced u → h ≡ suc (max (height l) (height r)) → Fact (node h l x r) (mk l x u)
mk-fact-R h l x r u f1 f2 f3 f4 bl bu eh = (mk-balanced l x u bl bu f4 f3, omega (mk-h l x u, node-h h l x r), omega (mk-h l x u, node-h h l x r), λ f q. absurd (omega (mk-h l x u, node-h h l x r)))

-- A settled node whose children are equal forces height 1, so with height at least 2 the children differ.
ne-of-settled : (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → 2 ≤ k → Settled (node k A y B) → height A ≢ height B
ne-of-settled k A y B hk g = λ p. absurd (omega (g p))

-- Left-grown numbers: the tree of height k is the left child, one above the right.
left-nums : (a b k : ℕ) → a ≤ suc b → b ≤ suc a → a ≤ k → k ≤ suc a → suc (suc b) ≤ k → (k ≡ suc a) × (a ≡ suc b) × (k ≡ suc (suc b))
left-nums a b k h1 h2 f1 f2 g = (omega, omega, omega)

-- Right-grown numbers: mirror image.
right-nums : (a b k : ℕ) → a ≤ suc b → b ≤ suc a → b ≤ k → k ≤ suc b → suc (suc a) ≤ k → (k ≡ suc b) × (b ≡ suc a) × (k ≡ suc (suc a))
right-nums a b k h1 h2 f1 f2 g = (omega, omega, omega)

-- Single left rotation: the taller child u is one above v, and v is one below.
left-single-nums : (u v k b : ℕ) → k ≡ suc (max u v) → u ≤ suc v → v ≤ suc u → u ≢ v → v ≤ u → k ≡ suc (suc b) → (u ≡ suc b) × (v ≡ b)
left-single-nums u v k b e1 i1 i2 ne lo kk = (omega, omega)

-- Double left rotation: v is the taller one.
left-double-nums : (u v k b : ℕ) → k ≡ suc (max u v) → u ≤ suc v → v ≤ suc u → u ≢ v → u < v → k ≡ suc (suc b) → (u ≡ b) × (v ≡ suc b)
left-double-nums u v k b e1 i1 i2 ne lt kk = (omega, omega)

-- Single right rotation: the taller child v is one above u.
right-single-nums : (u v a k : ℕ) → k ≡ suc (max u v) → u ≤ suc v → v ≤ suc u → u ≢ v → u ≤ v → k ≡ suc (suc a) → (v ≡ suc a) × (u ≡ a)
right-single-nums u v a k e1 i1 i2 ne lo kk = (omega, omega)

-- Double right rotation: u is the taller one.
right-double-nums : (u v a k : ℕ) → k ≡ suc (max u v) → u ≤ suc v → v ≤ suc u → u ≢ v → v < u → k ≡ suc (suc a) → (v ≡ a) × (u ≡ suc a)
right-double-nums u v a k e1 i1 i2 ne lt kk = (omega, omega)

-- Single left rotation, as a fact about the rotated node.
rot-LL : (h : ℕ) (l : Tree) (x : ℕ) (r A : Tree) (y : ℕ) (B : Tree) → Balanced A → Balanced B → Balanced r → height A ≡ suc (height r) → height B ≡ height r → h ≡ suc (suc (height r)) → Fact (node h l x r) (mk A y (mk B x r))
rot-LL h l x r A y B bA bB br eA eB eh = fact-same h l x r (mk A y (mk B x r)) (mk-balanced A y (mk B x r) bA (mk-balanced B x r bB br (omega) (omega)) (omega (mk-h B x r)) (omega (mk-h B x r))) (omega (mk-h A y (mk B x r), mk-h B x r))

-- Single right rotation, as a fact about the rotated node.
rot-RR : (h : ℕ) (l : Tree) (x : ℕ) (r C : Tree) (y : ℕ) (D : Tree) → Balanced l → Balanced C → Balanced D → height D ≡ suc (height l) → height C ≡ height l → h ≡ suc (suc (height l)) → Fact (node h l x r) (mk (mk l x C) y D)
rot-RR h l x r C y D bl bC bD eD eC eh = fact-same h l x r (mk (mk l x C) y D) (mk-balanced (mk l x C) y D (mk-balanced l x C bl bC (omega) (omega)) bD (omega (mk-h l x C)) (omega (mk-h l x C))) (omega (mk-h (mk l x C) y D, mk-h l x C))

-- Double left rotation, by cases on the inner node B.
dbl-fact-L : (h : ℕ) (l : Tree) (x : ℕ) (r A : Tree) (y : ℕ) (B : Tree) → Balanced A → Balanced B → Balanced r → height A ≡ height r → height B ≡ suc (height r) → h ≡ suc (height B) → Fact (node h l x r) (dbl-left A y B x r)
unfolding dbl-left
dbl-fact-L h l x r A y leaf bA bB br eA eB eh = absurd (omega (leaf-h, eB))
dbl-fact-L h l x r A y (node m C z D) bA bB br eA eB eh = fact-same h l x r (mk (mk A y C) z (mk D x r)) (mk-balanced (mk A y C) z (mk D x r) (mk-balanced A y C bA (bal-L m C z D bB) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r)) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r))) (mk-balanced D x r (bal-R m C z D bB) br (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r)) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r))) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r)) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r))) (omega (bal-eq m C z D bB, bal-le1 m C z D bB, bal-le2 m C z D bB, node-h m C z D, mk-h A y C, mk-h D x r, mk-h (mk A y C) z (mk D x r)))

-- Double right rotation, by cases on the inner node C.
dbl-fact-R : (h : ℕ) (l : Tree) (x : ℕ) (r C : Tree) (y : ℕ) (D : Tree) → Balanced l → Balanced C → Balanced D → height D ≡ height l → height C ≡ suc (height l) → h ≡ suc (height C) → Fact (node h l x r) (dbl-right l x C y D)
unfolding dbl-right
dbl-fact-R h l x r leaf y D bl bC bD eD eC eh = absurd (omega (leaf-h, eC))
dbl-fact-R h l x r (node m C1 z C2) y D bl bC bD eD eC eh = fact-same h l x r (mk (mk l x C1) z (mk C2 y D)) (mk-balanced (mk l x C1) z (mk C2 y D) (mk-balanced l x C1 bl (bal-L m C1 z C2 bC) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D)) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D))) (mk-balanced C2 y D (bal-R m C1 z C2 bC) bD (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D)) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D))) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D, mk-h (mk l x C1) z (mk C2 y D))) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D, mk-h (mk l x C1) z (mk C2 y D)))) (omega (bal-eq m C1 z C2 bC, bal-le1 m C1 z C2 bC, bal-le2 m C1 z C2 bC, node-h m C1 z C2, mk-h l x C1, mk-h C2 y D, mk-h (mk l x C1) z (mk C2 y D)))

-- The left grown child gives a left rebalancing: single or double rotation.
bal-left-heavy : (h : ℕ) (l : Tree) (x : ℕ) (r : Tree) (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → h ≡ suc (max (height l) (height r)) → Balanced r → Fact l (node k A y B) → (k ≡ suc (height l)) × (height l ≡ suc (height r)) × (k ≡ suc (suc (height r))) → height A ≢ height B → Fact (node h l x r) (heavy-left (node k A y B) x r)
unfolding heavy-left
bal-left-heavy h l x r k A y B eh br fl nums ne = cond-split (leb (height B) (height A)) (mk A y (mk B x r)) (dbl-left A y B x r) (λ t. Fact (node h l x r) t) (λ p. rot-LL h l x r A y B (bal-L k A y B fl.0) (bal-R k A y B fl.0) br (left-single-nums (height A) (height B) k (height r) (bal-eq k A y B fl.0) (bal-le1 k A y B fl.0) (bal-le2 k A y B fl.0) ne ((leb-eq-true_iff (height B) (height A)).0 p) nums.2).0 (left-single-nums (height A) (height B) k (height r) (bal-eq k A y B fl.0) (bal-le1 k A y B fl.0) (bal-le2 k A y B fl.0) ne ((leb-eq-true_iff (height B) (height A)).0 p) nums.2).1 (omega (nums.1, eh))) (λ q. dbl-fact-L h l x r A y B (bal-L k A y B fl.0) (bal-R k A y B fl.0) br (left-double-nums (height A) (height B) k (height r) (bal-eq k A y B fl.0) (bal-le1 k A y B fl.0) (bal-le2 k A y B fl.0) ne ((leb-eq-false_iff (height B) (height A)).0 q) nums.2).0 (left-double-nums (height A) (height B) k (height r) (bal-eq k A y B fl.0) (bal-le1 k A y B fl.0) (bal-le2 k A y B fl.0) ne ((leb-eq-false_iff (height B) (height A)).0 q) nums.2).1 (omega ((left-double-nums (height A) (height B) k (height r) (bal-eq k A y B fl.0) (bal-le1 k A y B fl.0) (bal-le2 k A y B fl.0) ne ((leb-eq-false_iff (height B) (height A)).0 q) nums.2).1, nums.1, eh)))

-- The right grown child gives a right rebalancing: single or double rotation.
bal-right-heavy : (h : ℕ) (l : Tree) (x : ℕ) (r : Tree) (k : ℕ) (C : Tree) (y : ℕ) (D : Tree) → h ≡ suc (max (height l) (height r)) → Balanced l → Fact r (node k C y D) → (k ≡ suc (height r)) × (height r ≡ suc (height l)) × (k ≡ suc (suc (height l))) → height C ≢ height D → Fact (node h l x r) (heavy-right l x (node k C y D))
unfolding heavy-right
bal-right-heavy h l x r k C y D eh bl fr nums ne = cond-split (leb (height C) (height D)) (mk (mk l x C) y D) (dbl-right l x C y D) (λ t. Fact (node h l x r) t) (λ p. rot-RR h l x r C y D bl (bal-L k C y D fr.0) (bal-R k C y D fr.0) (right-single-nums (height C) (height D) (height l) k (bal-eq k C y D fr.0) (bal-le1 k C y D fr.0) (bal-le2 k C y D fr.0) ne ((leb-eq-true_iff (height C) (height D)).0 p) nums.2).0 (right-single-nums (height C) (height D) (height l) k (bal-eq k C y D fr.0) (bal-le1 k C y D fr.0) (bal-le2 k C y D fr.0) ne ((leb-eq-true_iff (height C) (height D)).0 p) nums.2).1 (omega (nums.1, eh))) (λ q. dbl-fact-R h l x r C y D bl (bal-L k C y D fr.0) (bal-R k C y D fr.0) (right-double-nums (height C) (height D) (height l) k (bal-eq k C y D fr.0) (bal-le1 k C y D fr.0) (bal-le2 k C y D fr.0) ne ((leb-eq-false_iff (height C) (height D)).0 q) nums.2).0 (right-double-nums (height C) (height D) (height l) k (bal-eq k C y D fr.0) (bal-le1 k C y D fr.0) (bal-le2 k C y D fr.0) ne ((leb-eq-false_iff (height C) (height D)).0 q) nums.2).1 (omega ((right-double-nums (height C) (height D) (height l) k (bal-eq k C y D fr.0) (bal-le1 k C y D fr.0) (bal-le2 k C y D fr.0) ne ((leb-eq-false_iff (height C) (height D)).0 q) nums.2).1, nums.1, eh)))

-- Rebalancing when the left child grew and the right one is a leaf.
bal-left-leaf : (h : ℕ) (l : Tree) (x : ℕ) (r : Tree) → h ≡ suc (max (height l) (height r)) → Balanced r → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact l leaf → Fact (node h l x r) (bal leaf x r)
unfolding bal
bal-left-leaf h l x r eh br h1 h2 fl = cond-split (leb (suc (suc (height r))) (height leaf)) (heavy-left leaf x r) (cond (leb (suc (suc (height leaf))) (height r)) (heavy-right leaf x r) (mk leaf x r)) (λ t. Fact (node h l x r) t) (λ p. absurd (omega (leaf-h, (leb-eq-true_iff (suc (suc (height r))) (height leaf)).0 p))) (λ q. cond-split (leb (suc (suc (height leaf))) (height r)) (heavy-right leaf x r) (mk leaf x r) (λ t. Fact (node h l x r) t) (λ p2. absurd (omega (leaf-h, (leb-eq-true_iff (suc (suc (height leaf))) (height r)).0 p2, h2, fl.1))) (λ q2. mk-fact h l leaf r x fl.1 fl.2 (omega (leaf-h, fl.1)) (omega (leaf-h, h2, fl.1)) fl.0 br eh))

-- Rebalancing when the left child grew: the grown child is a node.
bal-left-node : (h : ℕ) (l : Tree) (x : ℕ) (r : Tree) (k : ℕ) (A : Tree) (y : ℕ) (B : Tree) → h ≡ suc (max (height l) (height r)) → Balanced r → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact l (node k A y B) → Fact (node h l x r) (bal (node k A y B) x r)
unfolding bal
bal-left-node h l x r k A y B eh br h1 h2 fl = cond-split (leb (suc (suc (height r))) (height (node k A y B))) (heavy-left (node k A y B) x r) (cond (leb (suc (suc (height (node k A y B)))) (height r)) (heavy-right (node k A y B) x r) (mk (node k A y B) x r)) (λ t. Fact (node h l x r) t) (λ p. bal-left-heavy h l x r k A y B eh br fl (left-nums (height l) (height r) k h1 h2 fl.1 fl.2 ((leb-eq-true_iff (suc (suc (height r))) (height (node k A y B))).0 p)) (ne-of-settled k A y B (omega ((leb-eq-true_iff (suc (suc (height r))) (height (node k A y B))).0 p, node-h k A y B)) (fl.3 (left-nums (height l) (height r) k h1 h2 fl.1 fl.2 ((leb-eq-true_iff (suc (suc (height r))) (height (node k A y B))).0 p)).0))) (λ q. cond-split (leb (suc (suc (height (node k A y B)))) (height r)) (heavy-right (node k A y B) x r) (mk (node k A y B) x r) (λ t. Fact (node h l x r) t) (λ p2. absurd (omega ((leb-eq-true_iff (suc (suc (height (node k A y B)))) (height r)).0 p2, node-h k A y B, fl.1, h2))) (λ q2. mk-fact h l (node k A y B) r x fl.1 fl.2 (omega (node-h k A y B, (leb-eq-false_iff (suc (suc (height r))) (height (node k A y B))).0 q)) (omega (node-h k A y B, fl.1, h2)) fl.0 br eh))

-- Rebalancing when the right child grew and the left one is a leaf.
bal-right-leaf : (h : ℕ) (l : Tree) (r : Tree) (x : ℕ) → h ≡ suc (max (height l) (height r)) → Balanced l → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact r leaf → Fact (node h l x r) (bal l x leaf)
unfolding bal
bal-right-leaf h l r x eh bl h1 h2 fr = cond-split (leb (suc (suc (height leaf))) (height l)) (heavy-left l x leaf) (cond (leb (suc (suc (height l))) (height leaf)) (heavy-right l x leaf) (mk l x leaf)) (λ t. Fact (node h l x r) t) (λ p. absurd (omega (leaf-h, (leb-eq-true_iff (suc (suc (height leaf))) (height l)).0 p, h1, fr.1))) (λ q. cond-split (leb (suc (suc (height l))) (height leaf)) (heavy-right l x leaf) (mk l x leaf) (λ t. Fact (node h l x r) t) (λ p2. absurd (omega (leaf-h, (leb-eq-true_iff (suc (suc (height l))) (height leaf)).0 p2))) (λ q2. mk-fact-R h l x r leaf (omega (leaf-h, fr.1)) fr.2 (omega (leaf-h, (leb-eq-false_iff (suc (suc (height l))) (height leaf)).0 q2)) (omega (leaf-h, h1, fr.1)) bl fr.0 eh))

-- Rebalancing when the right child grew: the grown child is a node.
bal-right-node : (h : ℕ) (l : Tree) (r : Tree) (x : ℕ) (k : ℕ) (C : Tree) (y : ℕ) (D : Tree) → h ≡ suc (max (height l) (height r)) → Balanced l → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact r (node k C y D) → Fact (node h l x r) (bal l x (node k C y D))
unfolding bal
bal-right-node h l r x k C y D eh bl h1 h2 fr = cond-split (leb (suc (suc (height (node k C y D)))) (height l)) (heavy-left l x (node k C y D)) (cond (leb (suc (suc (height l))) (height (node k C y D))) (heavy-right l x (node k C y D)) (mk l x (node k C y D))) (λ t. Fact (node h l x r) t) (λ p. absurd (omega (node-h k C y D, (leb-eq-true_iff (suc (suc (height (node k C y D)))) (height l)).0 p, h1, fr.1))) (λ q. cond-split (leb (suc (suc (height l))) (height (node k C y D))) (heavy-right l x (node k C y D)) (mk l x (node k C y D)) (λ t. Fact (node h l x r) t) (λ p2. bal-right-heavy h l x r k C y D eh bl fr (right-nums (height l) (height r) k h1 h2 fr.1 fr.2 ((leb-eq-true_iff (suc (suc (height l))) (height (node k C y D))).0 p2)) (ne-of-settled k C y D (omega ((leb-eq-true_iff (suc (suc (height l))) (height (node k C y D))).0 p2, node-h k C y D)) (fr.3 (right-nums (height l) (height r) k h1 h2 fr.1 fr.2 ((leb-eq-true_iff (suc (suc (height l))) (height (node k C y D))).0 p2)).0))) (λ q2. mk-fact-R h l x r (node k C y D) fr.1 fr.2 (omega (node-h k C y D, (leb-eq-false_iff (suc (suc (height l))) (height (node k C y D))).0 q2)) (omega (node-h k C y D, fr.1, h1)) bl fr.0 eh))

bal-left-fact : (h : ℕ) (l l' r : Tree) (x : ℕ) → h ≡ suc (max (height l) (height r)) → Balanced l → Balanced r → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact l l' → Fact (node h l x r) (bal l' x r)
bal-left-fact h l leaf r x eh bl br h1 h2 fl = bal-left-leaf h l x r eh br h1 h2 fl
bal-left-fact h l (node k A y B) r x eh bl br h1 h2 fl = bal-left-node h l x r k A y B eh br h1 h2 fl

bal-right-fact : (h : ℕ) (l r r' : Tree) (x : ℕ) → h ≡ suc (max (height l) (height r)) → Balanced l → Balanced r → height l ≤ suc (height r) → height r ≤ suc (height l) → Fact r r' → Fact (node h l x r) (bal l x r')
bal-right-fact h l r leaf x eh bl br h1 h2 fr = bal-right-leaf h l r x eh bl h1 h2 fr
bal-right-fact h l r (node k C y D) x eh bl br h1 h2 fr = bal-right-node h l r x k C y D eh bl h1 h2 fr

ins-facts : (k : ℕ) (t : Tree) → Balanced t → Balanced (ins k t) × (height t ≤ height (ins k t)) × (height (ins k t) ≤ suc (height t)) × (height (ins k t) ≡ suc (height t) → Settled (ins k t))
unfolding ins
ins-facts k leaf bt = (mk-balanced leaf k leaf bt bt omega omega, omega, omega, λ _ _. refl)
ins-facts k (node h l x r) bt = cond-fact (ltb k x) (node h l x r) (bal (ins k l) x r) (cond (eqb k x) (node h l x r) (bal l x (ins k r))) (bal-left-fact h l (ins k l) r x bt.0 bt.3 bt.4 bt.1 bt.2 (ins-facts k l bt.3)) (cond-fact (eqb k x) (node h l x r) (node h l x r) (bal l x (ins k r)) (keep-fact (node h l x r) bt) (bal-right-fact h l r (ins k r) x bt.0 bt.3 bt.4 bt.1 bt.2 (ins-facts k r bt.4)))

ins-ordered : (k : ℕ) (t : Tree) → Ascending (keys t) → Ascending (keys (ins k t))
ins-ordered k t o = ?ordered

-- Bool identities behind membership: each is a branch-by-branch check.
cond-or : (b c d : Bool) → cond b true (cond c true d) ≡ cond (cond b true c) true d
cond-or true c d = refl
cond-or false c d = refl

cond-comm : (a b c : Bool) → cond a true (cond b true c) ≡ cond b true (cond a true c)
cond-comm true true c = refl
cond-comm true false c = refl
cond-comm false true c = refl
cond-comm false false c = refl

-- Membership in an append is the disjunction of the two memberships.
mem-app : (x : ℕ) (xs ys : List ℕ) → member x (xs ++ ys) ≡ cond (member x xs) true (member x ys)
unfolding ◌++◌
mem-app x [] ys = refl
mem-app x (z ∷ zs) ys = ap (λ (s : Bool). cond (eqb x z) true s) (mem-app x zs ys) ∙ cond-or (eqb x z) (member x zs) (member x ys)

-- Membership as a Boolean fold over the tree itself, with the same shape as `ins`.
abbrev memT : ℕ → Tree → Bool
memT x leaf = false
memT x (node h l y r) = cond (eqb x y) true (cond (memT x l) true (memT x r))

mem-keys : (x : ℕ) (t : Tree) → member x (keys t) ≡ memT x t
mem-keys x leaf = refl
mem-keys x (node h l y r) = mem-app x (keys l) (y ∷ keys r) ∙ (ap (λ (s : Bool). cond s true (member x (y ∷ keys r))) (mem-keys x l) ∙ (ap (λ (s : Bool). cond (memT x l) true (cond (eqb x y) true s)) (mem-keys x r) ∙ cond-comm (memT x l) (eqb x y) (memT x r)))

-- The rotations keep the membership, as a Boolean identity.
dbl-left-mem : (x h : ℕ) (a : Tree) (y : ℕ) (b : Tree) (k : ℕ) (r : Tree) → memT x (dbl-left a y b k r) ≡ memT x (mk (node h a y b) k r)
unfolding dbl-left
dbl-left-mem x h a y leaf k r = grind_qf
dbl-left-mem x h a y (node h2 b1 z b2) k r = grind_qf

heavy-left-mem : (x : ℕ) (l : Tree) (k : ℕ) (r : Tree) → memT x (heavy-left l k r) ≡ memT x (mk l k r)
unfolding heavy-left
heavy-left-mem x leaf k r = refl
heavy-left-mem x (node h a y b) k r = cond-split (leb (height b) (height a)) (mk a y (mk b k r)) (dbl-left a y b k r) (λ t. memT x t ≡ memT x (mk (node h a y b) k r)) (λ p. grind_qf) (λ q. dbl-left-mem x h a y b k r)

dbl-right-mem : (x h : ℕ) (l : Tree) (k : ℕ) (c : Tree) (y : ℕ) (d : Tree) → memT x (dbl-right l k c y d) ≡ memT x (mk l k (node h c y d))
unfolding dbl-right
dbl-right-mem x h l k leaf y d = grind_qf
dbl-right-mem x h l k (node h2 c1 z c2) y d = grind_qf

heavy-right-mem : (x : ℕ) (l : Tree) (k : ℕ) (r : Tree) → memT x (heavy-right l k r) ≡ memT x (mk l k r)
unfolding heavy-right
heavy-right-mem x l k leaf = refl
heavy-right-mem x l k (node h c y d) = cond-split (leb (height c) (height d)) (mk (mk l k c) y d) (dbl-right l k c y d) (λ t. memT x t ≡ memT x (mk l k (node h c y d))) (λ p. grind_qf) (λ q. dbl-right-mem x h l k c y d)

bal-mem : (x : ℕ) (l : Tree) (k : ℕ) (r : Tree) → memT x (bal l k r) ≡ memT x (mk l k r)
unfolding bal
bal-mem x l k r = cond-split (leb (suc (suc (height r))) (height l)) (heavy-left l k r) (cond (leb (suc (suc (height l))) (height r)) (heavy-right l k r) (mk l k r)) (λ t. memT x t ≡ memT x (mk l k r)) (λ p. heavy-left-mem x l k r) (λ q. cond-split (leb (suc (suc (height l))) (height r)) (heavy-right l k r) (mk l k r) (λ t. memT x t ≡ memT x (mk l k r)) (λ p2. heavy-right-mem x l k r) (λ q2. refl))

ins-mem : (x k : ℕ) (t : Tree) → memT x (ins k t) ≡ cond (eqb x k) true (memT x t)
unfolding ins
ins-mem x k leaf = refl
ins-mem x k (node h l y r) = cond-split (ltb k y) (bal (ins k l) y r) (cond (eqb k y) (node h l y r) (bal l y (ins k r))) (λ t. memT x t ≡ cond (eqb x k) true (memT x (node h l y r))) (λ p. (bal-mem x (ins k l) y r ∙ ap (λ (s : Bool). cond (eqb x y) true (cond s true (memT x r))) (ins-mem x k l)) ∙ grind_qf) (λ q. cond-split (eqb k y) (node h l y r) (bal l y (ins k r)) (λ t. memT x t ≡ cond (eqb x k) true (memT x (node h l y r))) (λ e. grind) (λ e2. (bal-mem x l y (ins k r) ∙ ap (λ (s : Bool). cond (eqb x y) true (cond (memT x l) true s)) (ins-mem x k r)) ∙ grind_qf))

ins-members : (k x : ℕ) (t : Tree) → member x (keys (ins k t)) ≡ cond (eqb x k) true (member x (keys t))
ins-members k x t = mem-keys x (ins k t) ∙ (ins-mem x k t ∙ ap (λ (s : Bool). cond (eqb x k) true s) (sym (mem-keys x t)))

pub solution : Contract
solution = record { insert = ins ; ordered = ins-ordered ; balanced = λ k t bt. (ins-facts k t bt).0 ; members = ins-members }
```

I filled `ins-members` through a tree-level `memT` fold, using `++` unfolding and `grind_qf` on Bool identities; nothing was checked by the kernel. `ins-ordered` stays a hole because its BST bound lemmas are not written yet. The riskiest steps are `unfolding ◌++◌`, the `grind_qf` identities, and the `∙` chains.