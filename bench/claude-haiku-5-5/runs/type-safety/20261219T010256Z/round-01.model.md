I couldn't run the checker from here (I only have file read and search tools), so this file is unchecked. It's built from the library names I confirmed and from the skill's rules.

```antt
from challenge.Spec use Contract, Expr, Ty, Val, Typed, HasType, eval, add-vals, eq-vals, pick, lit, truth, plus, equal, ite, nat, bool, vnat, vbool, h-nat, h-bool, t-lit, t-truth, t-plus, t-equal, t-ite
from Prim.Native.Nat use ℕ, ◌+◌
from native.Bool use eqb
from std.Bool use Bool, true, false, false≢true
from std.Option use Option, none, some
from std.Path use ◌≡◌, refl, sym, ap, ◌∙◌, subst

-- Option helpers. Every case is explicit, so each one computes on constructors.

abbrev isSome : Option Ty → Bool
isSome none = false
isSome (some t) = true

abbrev fromOpt : Option Ty → Ty
fromOpt none = nat
fromOpt (some t) = t

-- Both operands must be nat; the result has type r.
abbrev natBin : Ty → Option Ty → Option Ty → Option Ty
natBin r none none = none
natBin r none (some nat) = none
natBin r none (some bool) = none
natBin r (some nat) none = none
natBin r (some nat) (some nat) = some r
natBin r (some nat) (some bool) = none
natBin r (some bool) none = none
natBin r (some bool) (some nat) = none
natBin r (some bool) (some bool) = none

-- The two branches of an if must agree.
abbrev joinTy : Option Ty → Option Ty → Option Ty
joinTy none none = none
joinTy none (some nat) = none
joinTy none (some bool) = none
joinTy (some nat) none = none
joinTy (some nat) (some nat) = some nat
joinTy (some nat) (some bool) = none
joinTy (some bool) none = none
joinTy (some bool) (some nat) = none
joinTy (some bool) (some bool) = some bool

abbrev iteTy : Option Ty → Option Ty → Option Ty → Option Ty
iteTy none oa ob = none
iteTy (some nat) oa ob = none
iteTy (some bool) oa ob = joinTy oa ob

-- Refutations and injectivity.
abs-none : (t : Ty) → none ≡ some t → ⊥
abs-none t p = let q : isSome none ≡ isSome (some t) = ap isSome p in false≢true q

ty-inj : (r t : Ty) → some r ≡ some t → r ≡ t
ty-inj r t p = let q : fromOpt (some r) ≡ fromOpt (some t) = ap fromOpt p in q

-- Decomposition of a successful check.
natBin-dec : (r : Ty) (o1 o2 : Option Ty) (t : Ty) → natBin r o1 o2 ≡ some t → (o1 ≡ some nat) × (o2 ≡ some nat) × (r ≡ t)
natBin-dec r none none t p = absurd (abs-none t p)
natBin-dec r none (some nat) t p = absurd (abs-none t p)
natBin-dec r none (some bool) t p = absurd (abs-none t p)
natBin-dec r (some nat) none t p = absurd (abs-none t p)
natBin-dec r (some nat) (some nat) t p = (refl, refl, ty-inj r t p)
natBin-dec r (some nat) (some bool) t p = absurd (abs-none t p)
natBin-dec r (some bool) none t p = absurd (abs-none t p)
natBin-dec r (some bool) (some nat) t p = absurd (abs-none t p)
natBin-dec r (some bool) (some bool) t p = absurd (abs-none t p)

join-dec : (o1 o2 : Option Ty) (t : Ty) → joinTy o1 o2 ≡ some t → (o1 ≡ some t) × (o2 ≡ some t)
join-dec none none t p = absurd (abs-none t p)
join-dec none (some nat) t p = absurd (abs-none t p)
join-dec none (some bool) t p = absurd (abs-none t p)
join-dec (some nat) none t p = absurd (abs-none t p)
join-dec (some nat) (some nat) t p = (p, p)
join-dec (some nat) (some bool) t p = absurd (abs-none t p)
join-dec (some bool) none t p = absurd (abs-none t p)
join-dec (some bool) (some nat) t p = absurd (abs-none t p)
join-dec (some bool) (some bool) t p = (p, p)

ite-dec : (oc oa ob : Option Ty) (t : Ty) → iteTy oc oa ob ≡ some t → (oc ≡ some bool) × (oa ≡ some t) × (ob ≡ some t)
ite-dec none oa ob t p = absurd (abs-none t p)
ite-dec (some nat) oa ob t p = absurd (abs-none t p)
ite-dec (some bool) oa ob t p = (refl, (join-dec oa ob t p).0, (join-dec oa ob t p).1)

-- The checker.
tc : Expr → Option Ty
tc (lit n) = some nat
tc (truth b) = some bool
tc (plus a b) = natBin nat (tc a) (tc b)
tc (equal a b) = natBin bool (tc a) (tc b)
tc (ite c a b) = iteTy (tc c) (tc a) (tc b)

tc-lit : (n : ℕ) → tc (lit n) ≡ some nat
unfolding tc
tc-lit n = refl

tc-truth : (b : Bool) → tc (truth b) ≡ some bool
unfolding tc
tc-truth b = refl

tc-plus : (a b : Expr) → tc (plus a b) ≡ natBin nat (tc a) (tc b)
unfolding tc
tc-plus a b = refl

tc-equal : (a b : Expr) → tc (equal a b) ≡ natBin bool (tc a) (tc b)
unfolding tc
tc-equal a b = refl

tc-ite : (c a b : Expr) → tc (ite c a b) ≡ iteTy (tc c) (tc a) (tc b)
unfolding tc
tc-ite c a b = refl

ite-same : (t : Ty) → iteTy (some bool) (some t) (some t) ≡ some t
ite-same nat = refl
ite-same bool = refl

-- Soundness: a checked program has the predicted type.
soundness : (e : Expr) (t : Ty) → tc e ≡ some t → Typed e t
soundness (lit n) t p = subst (λ x. Typed (lit n) x) (ty-inj nat t (sym (tc-lit n) ∙ p)) (t-lit n)
soundness (truth b) t p = subst (λ x. Typed (truth b) x) (ty-inj bool t (sym (tc-truth b) ∙ p)) (t-truth b)
soundness (plus a b) t p = subst (λ x. Typed (plus a b) x) (natBin-dec nat (tc a) (tc b) t (sym (tc-plus a b) ∙ p)).2 (t-plus a b (soundness a nat (natBin-dec nat (tc a) (tc b) t (sym (tc-plus a b) ∙ p)).0) (soundness b nat (natBin-dec nat (tc a) (tc b) t (sym (tc-plus a b) ∙ p)).1))
soundness (equal a b) t p = subst (λ x. Typed (equal a b) x) (natBin-dec bool (tc a) (tc b) t (sym (tc-equal a b) ∙ p)).2 (t-equal a b (soundness a nat (natBin-dec bool (tc a) (tc b) t (sym (tc-equal a b) ∙ p)).0) (soundness b nat (natBin-dec bool (tc a) (tc b) t (sym (tc-equal a b) ∙ p)).1))
soundness (ite c a b) t p = t-ite c a b t (soundness c bool (ite-dec (tc c) (tc a) (tc b) t (sym (tc-ite c a b) ∙ p)).0) (soundness a t (ite-dec (tc c) (tc a) (tc b) t (sym (tc-ite c a b) ∙ p)).1) (soundness b t (ite-dec (tc c) (tc a) (tc b) t (sym (tc-ite c a b) ∙ p)).2)

-- Completeness: a well-typed program is accepted with its type.
completeness : (e : Expr) (t : Ty) → Typed e t → tc e ≡ some t
completeness (lit n) nat (t-lit n) = tc-lit n
completeness (lit n) bool h = elim h [ ]
completeness (truth b) bool (t-truth b) = tc-truth b
completeness (truth b) nat h = elim h [ ]
completeness (plus a b) nat (t-plus a b ha hb) = tc-plus a b ∙ (ap (λ x. natBin nat x (tc b)) (completeness a nat ha) ∙ ap (λ y. natBin nat (some nat) y) (completeness b nat hb))
completeness (plus a b) bool h = elim h [ ]
completeness (equal a b) bool (t-equal a b ha hb) = tc-equal a b ∙ (ap (λ x. natBin bool x (tc b)) (completeness a nat ha) ∙ ap (λ y. natBin bool (some nat) y) (completeness b nat hb))
completeness (equal a b) nat h = elim h [ ]
completeness (ite c a b) t (t-ite c a b t hc ha hb) = tc-ite c a b ∙ (ap (λ x. iteTy x (tc a) (tc b)) (completeness c bool hc) ∙ (ap (λ x. iteTy (some bool) x (tc b)) (completeness a t ha) ∙ (ap (λ x. iteTy (some bool) (some t) x) (completeness b t hb) ∙ ite-same t)))

-- Evaluation. Res t e is the value that e evaluates to, at type t, as a plain nat or bool.
abbrev Res : Ty → Expr → Type 0
Res nat e = (n : ℕ) × (eval e ≡ some (vnat n))
Res bool e = (b : Bool) × (eval e ≡ some (vbool b))

plus-res : (x y : ℕ) (a b : Expr) → eval a ≡ some (vnat x) → eval b ≡ some (vnat y) → eval (plus a b) ≡ some (vnat (x + y))
plus-res x y a b pa pb = ap (λ w. add-vals w (eval b)) pa ∙ ap (λ w. add-vals (some (vnat x)) w) pb

eq-res : (x y : ℕ) (a b : Expr) → eval a ≡ some (vnat x) → eval b ≡ some (vnat y) → eval (equal a b) ≡ some (vbool (eqb x y))
eq-res x y a b pa pb = ap (λ w. eq-vals w (eval b)) pa ∙ ap (λ w. eq-vals (some (vnat x)) w) pb

ite-res : (t : Ty) (c a b : Expr) (bc : Bool) → eval c ≡ some (vbool bc) → Res t a → Res t b → Res t (ite c a b)
ite-res nat c a b true pc ra rb = (ra.0, ap (λ w. pick w (eval a) (eval b)) pc ∙ ra.1)
ite-res nat c a b false pc ra rb = (rb.0, ap (λ w. pick w (eval a) (eval b)) pc ∙ rb.1)
ite-res bool c a b true pc ra rb = (ra.0, ap (λ w. pick w (eval a) (eval b)) pc ∙ ra.1)
ite-res bool c a b false pc ra rb = (rb.0, ap (λ w. pick w (eval a) (eval b)) pc ∙ rb.1)

safeR : (e : Expr) (t : Ty) → Typed e t → Res t e
safeR (lit n) nat (t-lit n) = (n, refl)
safeR (lit n) bool h = elim h [ ]
safeR (truth b) bool (t-truth b) = (b, refl)
safeR (truth b) nat h = elim h [ ]
safeR (plus a b) nat (t-plus a b ha hb) = ((safeR a nat ha).0 + (safeR b nat hb).0, plus-res (safeR a nat ha).0 (safeR b nat hb).0 a b (safeR a nat ha).1 (safeR b nat hb).1)
safeR (plus a b) bool h = elim h [ ]
safeR (equal a b) bool (t-equal a b ha hb) = (eqb (safeR a nat ha).0 (safeR b nat hb).0, eq-res (safeR a nat ha).0 (safeR b nat hb).0 a b (safeR a nat ha).1 (safeR b nat hb).1)
safeR (equal a b) nat h = elim h [ ]
safeR (ite c a b) t (t-ite c a b t hc ha hb) = ite-res t c a b (safeR c bool hc).0 (safeR c bool hc).1 (safeR a t ha) (safeR b t hb)

res-to-safe : (t : Ty) (e : Expr) → Res t e → (v : Val) × (eval e ≡ some v) × HasType v t
res-to-safe nat e r = (vnat r.0, r.1, h-nat r.0)
res-to-safe bool e r = (vbool r.0, r.1, h-bool r.0)

safety : (e : Expr) (t : Ty) → Typed e t → (v : Val) × (eval e ≡ some v) × HasType v t
safety e t h = res-to-safe t e (safeR e t h)

pub solution : Contract
solution = record { check = tc; sound = soundness; complete = completeness; safe = safety }
```

The file uses no axioms or holes. The checker is `tc`, which is an Option-valued inference. Its soundness and completeness go through three small decomposition lemmas, and evaluation is proved by recursion on the typing derivation. The likeliest failure points are the explicit `elim h [ ]` clauses for ill-typed index combinations, and the `unfolding tc` lines.