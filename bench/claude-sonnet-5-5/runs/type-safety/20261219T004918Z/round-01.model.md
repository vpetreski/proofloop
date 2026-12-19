```antt
from Prim.Native.Nat use ℕ, ◌+◌
from challenge.Spec use Contract, Ty, nat, bool, Expr, lit, truth, plus, equal, ite, Val, vnat, vbool, Typed, t-lit, t-truth, t-plus, t-equal, t-ite, HasType, h-nat, h-bool, eval, add-vals, eq-vals, pick
from native.Bool use eqb
from std.Bool use Bool, true, false
from std.Option use Option, none, some
from std.Path use subst, refl, ◌∙◌, ◌≡◌

-- The checker

abbrev ck-plus : Option Ty → Option Ty → Option Ty
ck-plus (some nat) (some nat) = some nat
ck-plus _ _ = none

abbrev ck-equal : Option Ty → Option Ty → Option Ty
ck-equal (some nat) (some nat) = some bool
ck-equal _ _ = none

abbrev ck-same : Option Ty → Option Ty → Option Ty
ck-same (some nat) (some nat) = some nat
ck-same (some bool) (some bool) = some bool
ck-same _ _ = none

abbrev ck-ite : Option Ty → Option Ty → Option Ty → Option Ty
ck-ite (some bool) ra rb = ck-same ra rb
ck-ite _ ra rb = none

abbrev chk : Expr → Option Ty
chk (lit n) = some nat
chk (truth b) = some bool
chk (plus a b) = ck-plus (chk a) (chk b)
chk (equal a b) = ck-equal (chk a) (chk b)
chk (ite c a b) = ck-ite (chk c) (chk a) (chk b)

-- Soundness

abbrev Ok : Expr → Option Ty → Type 0
Ok e none = Unit
Ok e (some t) = Typed e t

ok-plus : (a b : Expr) (ra rb : Option Ty) → Ok a ra → Ok b rb → Ok (plus a b) (ck-plus ra rb)
ok-plus a b none none xa xb = tt
ok-plus a b none (some nat) xa xb = tt
ok-plus a b none (some bool) xa xb = tt
ok-plus a b (some nat) none xa xb = tt
ok-plus a b (some nat) (some nat) xa xb = t-plus a b xa xb
ok-plus a b (some nat) (some bool) xa xb = tt
ok-plus a b (some bool) none xa xb = tt
ok-plus a b (some bool) (some nat) xa xb = tt
ok-plus a b (some bool) (some bool) xa xb = tt

ok-equal : (a b : Expr) (ra rb : Option Ty) → Ok a ra → Ok b rb → Ok (equal a b) (ck-equal ra rb)
ok-equal a b none none xa xb = tt
ok-equal a b none (some nat) xa xb = tt
ok-equal a b none (some bool) xa xb = tt
ok-equal a b (some nat) none xa xb = tt
ok-equal a b (some nat) (some nat) xa xb = t-equal a b xa xb
ok-equal a b (some nat) (some bool) xa xb = tt
ok-equal a b (some bool) none xa xb = tt
ok-equal a b (some bool) (some nat) xa xb = tt
ok-equal a b (some bool) (some bool) xa xb = tt

ok-same : (c a b : Expr) (ra rb : Option Ty) → Typed c bool → Ok a ra → Ok b rb → Ok (ite c a b) (ck-same ra rb)
ok-same c a b none none xc xa xb = tt
ok-same c a b none (some nat) xc xa xb = tt
ok-same c a b none (some bool) xc xa xb = tt
ok-same c a b (some nat) none xc xa xb = tt
ok-same c a b (some nat) (some nat) xc xa xb = t-ite c a b nat xc xa xb
ok-same c a b (some nat) (some bool) xc xa xb = tt
ok-same c a b (some bool) none xc xa xb = tt
ok-same c a b (some bool) (some nat) xc xa xb = tt
ok-same c a b (some bool) (some bool) xc xa xb = t-ite c a b bool xc xa xb

ok-ite : (c a b : Expr) (rc ra rb : Option Ty) → Ok c rc → Ok a ra → Ok b rb → Ok (ite c a b) (ck-ite rc ra rb)
ok-ite c a b none ra rb xc xa xb = tt
ok-ite c a b (some nat) ra rb xc xa xb = tt
ok-ite c a b (some bool) ra rb xc xa xb = ok-same c a b ra rb xc xa xb

ok-all : (e : Expr) → Ok e (chk e)
ok-all (lit n) = t-lit n
ok-all (truth b) = t-truth b
ok-all (plus a b) = ok-plus a b (chk a) (chk b) (ok-all a) (ok-all b)
ok-all (equal a b) = ok-equal a b (chk a) (chk b) (ok-all a) (ok-all b)
ok-all (ite c a b) = ok-ite c a b (chk c) (chk a) (chk b) (ok-all c) (ok-all a) (ok-all b)

sound-chk : (e : Expr) (t : Ty) → chk e ≡ some t → Typed e t
sound-chk e t h = subst (Ok e) h (ok-all e)

-- Completeness

ck-plus-lem : (ra rb : Option Ty) → ra ≡ some nat → rb ≡ some nat → ck-plus ra rb ≡ some nat
ck-plus-lem ra rb ea eb = rw (ea, eb) refl

ck-equal-lem : (ra rb : Option Ty) → ra ≡ some nat → rb ≡ some nat → ck-equal ra rb ≡ some bool
ck-equal-lem ra rb ea eb = rw (ea, eb) refl

ck-same-t : (t : Ty) → ck-ite (some bool) (some t) (some t) ≡ some t
ck-same-t nat = refl
ck-same-t bool = refl

ck-ite-lem : (rc ra rb : Option Ty) (t : Ty) → rc ≡ some bool → ra ≡ some t → rb ≡ some t → ck-ite rc ra rb ≡ some t
ck-ite-lem rc ra rb t ec ea eb = rw (ec, ea, eb) (ck-same-t t)

complete-chk : (e : Expr) (t : Ty) → Typed e t → chk e ≡ some t
complete-chk e s (t-lit n) = refl
complete-chk e s (t-truth b) = refl
complete-chk e s (t-plus a b ta tb) = ck-plus-lem (chk a) (chk b) (complete-chk a nat ta) (complete-chk b nat tb)
complete-chk e s (t-equal a b ta tb) = ck-equal-lem (chk a) (chk b) (complete-chk a nat ta) (complete-chk b nat tb)
complete-chk e s (t-ite c a b t tc ta tb) = ck-ite-lem (chk c) (chk a) (chk b) t (complete-chk c bool tc) (complete-chk a t ta) (complete-chk b t tb)

-- Safety

add-vals-lem : (x y : ℕ) (ra rb : Option Val) → ra ≡ some (vnat x) → rb ≡ some (vnat y) → add-vals ra rb ≡ some (vnat (x + y))
add-vals-lem x y ra rb ea eb = rw (ea, eb) refl

eq-vals-lem : (x y : ℕ) (ra rb : Option Val) → ra ≡ some (vnat x) → rb ≡ some (vnat y) → eq-vals ra rb ≡ some (vbool (eqb x y))
eq-vals-lem x y ra rb ea eb = rw (ea, eb) refl

pick-true : (rc ra rb : Option Val) → rc ≡ some (vbool true) → pick rc ra rb ≡ ra
pick-true rc ra rb e = rw e refl

pick-false : (rc ra rb : Option Val) → rc ≡ some (vbool false) → pick rc ra rb ≡ rb
pick-false rc ra rb e = rw e refl

safe-plus : (a b : Expr) (v w : Val) → HasType v nat → HasType w nat → eval a ≡ some v → eval b ≡ some w
  → (u : Val) × (eval (plus a b) ≡ some u) × HasType u nat
safe-plus a b v w (h-nat x) (h-nat y) ea eb = (vnat (x + y), add-vals-lem x y (eval a) (eval b) ea eb, h-nat (x + y))

safe-equal : (a b : Expr) (v w : Val) → HasType v nat → HasType w nat → eval a ≡ some v → eval b ≡ some w
  → (u : Val) × (eval (equal a b) ≡ some u) × HasType u bool
safe-equal a b v w (h-nat x) (h-nat y) ea eb = (vbool (eqb x y), eq-vals-lem x y (eval a) (eval b) ea eb, h-bool (eqb x y))

safe-ite : (c a b : Expr) (t : Ty) (vc : Val) → HasType vc bool → eval c ≡ some vc
  → ((u : Val) × (eval a ≡ some u) × HasType u t)
  → ((u : Val) × (eval b ≡ some u) × HasType u t)
  → (u : Val) × (eval (ite c a b) ≡ some u) × HasType u t
safe-ite c a b t vc (h-bool true) ec ra rb = (ra.0, pick-true (eval c) (eval a) (eval b) ec ∙ ra.1, ra.2)
safe-ite c a b t vc (h-bool false) ec ra rb = (rb.0, pick-false (eval c) (eval a) (eval b) ec ∙ rb.1, rb.2)

safe-chk : (e : Expr) (t : Ty) → Typed e t → (v : Val) × (eval e ≡ some v) × HasType v t
safe-chk e s (t-lit n) = (vnat n, refl, h-nat n)
safe-chk e s (t-truth b) = (vbool b, refl, h-bool b)
safe-chk e s (t-plus a b ta tb) =
  safe-plus a b (safe-chk a nat ta).0 (safe-chk b nat tb).0 (safe-chk a nat ta).2 (safe-chk b nat tb).2 (safe-chk a nat ta).1 (safe-chk b nat tb).1
safe-chk e s (t-equal a b ta tb) =
  safe-equal a b (safe-chk a nat ta).0 (safe-chk b nat tb).0 (safe-chk a nat ta).2 (safe-chk b nat tb).2 (safe-chk a nat ta).1 (safe-chk b nat tb).1
safe-chk e s (t-ite c a b t tc ta tb) =
  safe-ite c a b t (safe-chk c bool tc).0 (safe-chk c bool tc).2 (safe-chk c bool tc).1 (safe-chk a t ta) (safe-chk b t tb)

pub solution : Contract
solution = record { check = chk; sound = sound-chk; complete = complete-chk; safe = safe-chk }
```

I wrote a type checker `chk` that returns `some nat`, `some bool` or `none`, built from small `abbrev` combinators. Soundness goes through `Ok e r`, which is `Unit` when `r` is `none` and `Typed e t` when `r` is `some t`. Completeness and safety recurse over the `Typed` derivation. Helper lemmas generalize the `Option` values so that `rw` has plain variables to rewrite. I could not run the checker here, so none of this is checked. Expect small syntax or elaboration fixes on the next round, such as tuple patterns, `rw` behaviour and implicit levels of `Unit`.