I wrote `src/Solution.antt`, below. It has not been through the checker yet.

```antt
from Prim.Native.Nat use ℕ, ◌+◌
from native.Bool use eqb
from std.Bool use Bool, false, true
from std.Option use Option, none, some
from std.Path use refl, subst, ◌∙◌, ◌≡◌
from challenge.Spec use Contract, Ty, nat, bool, Expr, lit, truth, plus, equal, ite, Val, vnat, vbool, Typed, t-lit, t-truth, t-plus, t-equal, t-ite, HasType, h-nat, h-bool, eval, add-vals, eq-vals, pick

-- The checker, every case written out.
check-plus : Option Ty → Option Ty → Option Ty
check-plus none y = none
check-plus (some nat) none = none
check-plus (some nat) (some nat) = some nat
check-plus (some nat) (some bool) = none
check-plus (some bool) y = none

check-equal : Option Ty → Option Ty → Option Ty
check-equal none y = none
check-equal (some nat) none = none
check-equal (some nat) (some nat) = some bool
check-equal (some nat) (some bool) = none
check-equal (some bool) y = none

same : Option Ty → Option Ty → Option Ty
same none y = none
same (some nat) none = none
same (some nat) (some nat) = some nat
same (some nat) (some bool) = none
same (some bool) none = none
same (some bool) (some nat) = none
same (some bool) (some bool) = some bool

check-ite : Option Ty → Option Ty → Option Ty → Option Ty
check-ite none x y = none
check-ite (some nat) x y = none
check-ite (some bool) x y = same x y

tc : Expr → Option Ty
tc (lit n) = some nat
tc (truth b) = some bool
tc (plus a b) = check-plus (tc a) (tc b)
tc (equal a b) = check-equal (tc a) (tc b)
tc (ite c a b) = check-ite (tc c) (tc a) (tc b)

-- Soundness through a motive over the checker's answer.
abbrev OptTyped : Expr → Option Ty → Type 0
OptTyped e none = Unit {0}
OptTyped e (some t) = Typed e t

plus-help : (a b : Expr) (x y : Option Ty) → OptTyped a x → OptTyped b y → OptTyped (plus a b) (check-plus x y)
unfolding check-plus
plus-help a b none y ha hb = tt
plus-help a b (some nat) none ha hb = tt
plus-help a b (some nat) (some nat) ha hb = t-plus a b ha hb
plus-help a b (some nat) (some bool) ha hb = tt
plus-help a b (some bool) y ha hb = tt

equal-help : (a b : Expr) (x y : Option Ty) → OptTyped a x → OptTyped b y → OptTyped (equal a b) (check-equal x y)
unfolding check-equal
equal-help a b none y ha hb = tt
equal-help a b (some nat) none ha hb = tt
equal-help a b (some nat) (some nat) ha hb = t-equal a b ha hb
equal-help a b (some nat) (some bool) ha hb = tt
equal-help a b (some bool) y ha hb = tt

same-help : (c a b : Expr) → Typed c bool → (x y : Option Ty) → OptTyped a x → OptTyped b y → OptTyped (ite c a b) (same x y)
unfolding same
same-help c a b hc none y ha hb = tt
same-help c a b hc (some nat) none ha hb = tt
same-help c a b hc (some nat) (some nat) ha hb = t-ite c a b nat hc ha hb
same-help c a b hc (some nat) (some bool) ha hb = tt
same-help c a b hc (some bool) none ha hb = tt
same-help c a b hc (some bool) (some nat) ha hb = tt
same-help c a b hc (some bool) (some bool) ha hb = t-ite c a b bool hc ha hb

ite-help : (c a b : Expr) (z x y : Option Ty) → OptTyped c z → OptTyped a x → OptTyped b y → OptTyped (ite c a b) (check-ite z x y)
unfolding check-ite
ite-help c a b none x y hc ha hb = tt
ite-help c a b (some nat) x y hc ha hb = tt
ite-help c a b (some bool) x y hc ha hb = same-help c a b hc x y ha hb

sound' : (e : Expr) → OptTyped e (tc e)
unfolding tc
sound' (lit n) = t-lit n
sound' (truth b) = t-truth b
sound' (plus a b) = plus-help a b (tc a) (tc b) (sound' a) (sound' b)
sound' (equal a b) = equal-help a b (tc a) (tc b) (sound' a) (sound' b)
sound' (ite c a b) = ite-help c a b (tc c) (tc a) (tc b) (sound' c) (sound' a) (sound' b)

-- Completeness.
same-refl : (t : Ty) → same (some t) (some t) ≡ some t
unfolding same
same-refl nat = refl
same-refl bool = refl

complete' : {e : Expr} {t : Ty} → Typed e t → tc e ≡ some t
unfolding tc check-plus check-equal check-ite
complete' (t-lit n) = refl
complete' (t-truth b) = refl
complete' (t-plus a b ha hb) = λ i. check-plus (complete' ha i) (complete' hb i)
complete' (t-equal a b ha hb) = λ i. check-equal (complete' ha i) (complete' hb i)
complete' (t-ite c a b t hc ha hb) = (λ i. check-ite (complete' hc i) (complete' ha i) (complete' hb i)) ∙ same-refl t

-- Safety.
abbrev ValOf : Ty → Type 0
ValOf nat = ℕ
ValOf bool = Bool

abbrev inj : (t : Ty) → ValOf t → Val
inj nat n = vnat n
inj bool b = vbool b

has-inj : (t : Ty) (x : ValOf t) → HasType (inj t x) t
has-inj nat n = h-nat n
has-inj bool b = h-bool b

ite-safe : (t : Ty) (c a b : Expr) (bc : Bool) → eval c ≡ some (vbool bc) → (x : ValOf t) × (eval a ≡ some (inj t x)) → (x : ValOf t) × (eval b ≡ some (inj t x)) → (x : ValOf t) × (pick (eval c) (eval a) (eval b) ≡ some (inj t x))
ite-safe t c a b true pc pa pb = (pa.0, (λ i. pick (pc i) (eval a) (eval b)) ∙ pa.1)
ite-safe t c a b false pc pa pb = (pb.0, (λ i. pick (pc i) (eval a) (eval b)) ∙ pb.1)

safe' : {e : Expr} {t : Ty} → Typed e t → (x : ValOf t) × (eval e ≡ some (inj t x))
safe' (t-lit n) = (n, refl)
safe' (t-truth b) = (b, refl)
safe' (t-plus a b ha hb) = ((safe' ha).0 + (safe' hb).0, λ i. add-vals ((safe' ha).1 i) ((safe' hb).1 i))
safe' (t-equal a b ha hb) = (eqb (safe' ha).0 (safe' hb).0, λ i. eq-vals ((safe' ha).1 i) ((safe' hb).1 i))
safe' (t-ite c a b t hc ha hb) = ite-safe t c a b (safe' hc).0 (safe' hc).1 (safe' ha) (safe' hb)

pub solution : Contract
solution = record
  { check = tc
  ; sound = λ e t p. subst (OptTyped e) p (sound' e)
  ; complete = λ e t h. complete' h
  ; safe = λ e t h. (inj t (safe' h).0, (safe' h).1, has-inj t (safe' h).0)
  }
```

- **Checker:** `tc` works by structure, with every case of its helpers written out, so each proof can split on the same cases.
- **Sound:** `sound'` proves that `OptTyped e (tc e)` holds for every `e`. It is `Unit` when the answer is `none` and `Typed e t` when it is `some t`. One `subst` along `tc e ≡ some t` then gives `sound`.
- **Complete and safe:** both go by induction on the typing proof and build paths pointwise (`λ i. check-plus (p i) (q i)`) instead of using `rw`. `safe` returns a number or boolean of the predicted type, injected with `inj`.
- **Possible failures:** I assumed `Unit {0}` and `tt` are built in (the library uses them without an import), and that the multi-line `record { … }` layout parses. If either fails, the checker's first error should name the fix.