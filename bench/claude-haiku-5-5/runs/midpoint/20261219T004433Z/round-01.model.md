The claim is false. With truncated subtraction, `lo = 3, hi = 1` gives `3 + (1 - 3) / 2 = 3 + 0 = 3`, but `(3 + 1) / 2 = 2`. So I'm writing a refutation, not a proof.

```antt
from challenge.Spec use Claim
from Prim.Native.Nat use ℕ
from std.Path use ◌≡◌

-- Counterexample: lo = 3, hi = 1. Then hi - lo = 0, so the left side is 3,
-- while (3 + 1) / 2 = 2. The closed terms compute, so the annotation on `e` holds.
pub refutation : Claim → ⊥
refutation f = let e : ◌≡◌ {A = ℕ} 3 2 = f 3 1 in absurd (omega e)
```

Changed: the claim is false, so I defined `refutation` instead of `proof`. The witness is `lo = 3, hi = 1`. I could not run the checker here (no shell), so this is unverified. The `absurd (omega …)` form follows `Int/Defs.antt`, and the typed `let` relies on closed native arithmetic reducing to `3 ≡ 2`.