import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators

/-! A polynomial bound on the number of count vectors. -/
namespace QuantumCommon

theorem task_choose (d n : ℕ) : (d + n - 1).choose n ≤ (n + 1) ^ d := by
  let counts (m : Sym (Fin d) n) (i : Fin d) : Fin (n+1) :=
    ⟨m.val.count i, (Multiset.count_le_card i m.val).trans_lt (by rw [m.property]; exact Nat.lt_succ_self _)⟩
  have hi : Function.Injective counts := by
    intro a b h
    apply Sym.ext
    apply Multiset.ext.mpr
    intro i
    exact congrArg Fin.val (congrFun h i)
  simpa only [Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective counts hi

theorem task_span (F : Type) [Fintype F] (n : ℕ) :
    (Fintype.card F ^ 2 + n - 1).choose n ≤ (n + 1) ^ (Fintype.card F ^ 2) :=
  task_choose _ n

end QuantumCommon
