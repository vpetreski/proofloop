Fine; I'll write from the given spec.

```antt
from challenge.Spec use Contract, Expr, Instr, num, var, add, mul, push, load, iadd, imul, eval, step, exec
from Prim.Native.Nat use ℕ
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌∙◌, ◌≡◌

comp : Expr → List Instr → List Instr
comp (num n) k = push n ∷ k
comp (var i) k = load i ∷ k
comp (add a b) k = comp a (comp b (iadd ∷ k))
comp (mul a b) k = comp a (comp b (imul ∷ k))

comp-correct : (env : ℕ → ℕ) (e : Expr) (k : List Instr) (s : List ℕ)
  → exec env (comp e k) s ≡ exec env k (eval env e ∷ s)
unfolding comp
comp-correct env (num n) k s = refl
comp-correct env (var i) k s = refl
comp-correct env (add a b) k s =
  comp-correct env a (comp b (iadd ∷ k)) s ∙ comp-correct env b (iadd ∷ k) (eval env a ∷ s)
comp-correct env (mul a b) k s =
  comp-correct env a (comp b (imul ∷ k)) s ∙ comp-correct env b (imul ∷ k) (eval env a ∷ s)

pub solution : Contract
solution = record { compile = λ e. comp e []; correct = λ env e s. comp-correct env e [] s }
```

I used an accumulator-style compiler, `comp e k`, which emits code for `e` followed by `k`. This avoids a lemma about appending programs. `comp-correct` is proved by induction on `e`, with the recursive calls chained by `∙`. I haven't run the checker, so none of this is verified. The risky parts are the `record { … }` syntax and whether `refl` and `∙` unify without help.