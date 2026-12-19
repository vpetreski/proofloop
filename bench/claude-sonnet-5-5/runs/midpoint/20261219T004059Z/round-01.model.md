```antt
from Prim.Native.Nat use ℕ, suc, zero
from challenge.Spec use Claim
from native.Nat use suc-ne-zero

pub refutation : Claim → ⊥
refutation c = suc-ne-zero zero (c 1 0)
```

The claim is false, so I defined `refutation` instead of `proof`. With `lo = 1` and `hi = 0`, subtraction stops at zero, so the left side is `1 + (0 - 1) / 2 = 1`. The right side is `(1 + 0) / 2 = 0`. Closed native arithmetic should compute these, so `c 1 0` has type `1 ≡ 0`. `suc-ne-zero zero` turns that into `⊥`.

I couldn't run the checker here, so the file is untested. The step I'm least sure of is whether `1` and `suc zero` compare as equal.