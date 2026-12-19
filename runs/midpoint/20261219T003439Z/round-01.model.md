The claim is false, so the file below is a refutation instead of a proof.

```antt
from challenge.Spec use Claim
from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌/◌
from std.Path use ◌≡◌

pub refutation : Claim → ⊥
refutation c = clash (c 2 0)
  where
    clash : 2 + (0 - 2) / 2 ≡ (2 + 0) / 2 → ⊥
    clash h = omega
```

1. The counterexample is lo = 2, hi = 0. Subtraction stops at zero, so the left side is 2 + 0 / 2 = 2, while the right side is 2 / 2 = 1.
2. `c 2 0` therefore gives `2 ≡ 1`, and `omega` turns that clash of numbers into `⊥`, as `no_half` does in `OmegaExamples.antt`.
3. I haven't run the checker, so the next round will show whether the kernel accepts this. One risk is that `Lib.antt` as printed imports `proof`, which this file doesn't define.