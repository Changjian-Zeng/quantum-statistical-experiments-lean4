import QuantumSynergy.TripleOps
import QuantumSynergy.TotalSearch
import Mathlib.Algebra.BigOperators.Fin

namespace QuantumSynergy

def tSum : {n : ℕ} → (Fin n → Triple) → Triple
  | 0, _ => (0,0,0)
  | _ + 1, v => tplus (v 0) (tSum fun i => v i.succ)

theorem value_sum {n : ℕ} (v : Fin n → Triple) : value (tSum v) = ∑ i, value (v i) := by
  induction n with
  | zero => simp [tSum, value]
  | succ n ih => rw [tSum, value_plus, ih, Fin.sum_univ_succ]

private theorem sum_of_entries {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → Triple}
    (hf : ∀ i, Primrec (fun x => f x i)) : Primrec (fun x => tSum (f x)) := by
  induction n with
  | zero => exact Primrec.const (0,0,0)
  | succ n ih =>
    exact prim_plus.comp (hf 0) (ih (f := fun x i => f x i.succ) fun i => hf i.succ)

theorem prim_sum {n : ℕ} : Primrec (@tSum n) :=
  sum_of_entries (f := id) fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i)

theorem comp_sum {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → Triple}
    (hf : ∀ i, Computable (fun x => f x i)) : Computable (fun x => tSum (f x)) :=
  prim_sum.to_comp.comp (finite_vector hf)

end QuantumSynergy
