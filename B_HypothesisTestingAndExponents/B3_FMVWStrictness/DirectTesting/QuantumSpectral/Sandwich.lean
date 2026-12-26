import QuantumSpectral.Optimal
import QuantumSpectral.Joining
import QuantumSpectral.Greedy
import QuantumSpectral.Lower

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable (a : α → ℝ) (b : β → ℝ) (P : α → Mat ι) (Q : β → Mat ι)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0)

omit [DecidableEq α] [DecidableEq β] in
include hp hq in
theorem risk_synth (T : Mat ι) :
    risk (synth a P) (synth b Q) T =
      (∑ i, a i * err true T (P i)) + ∑ j, b j * err false T (Q j) := by
  rw [risk, synth_trace, synth_trace]
  simp only [err, Bool.false_eq_true, ite_false, ite_true, proj_trace (hp _), proj_trace (hq _)]

include ha hb hp hq op oq
theorem upper :
    ∃ T : Mat ι, Eff T ∧ risk (synth a P) (synth b Q) T ≤ 4 * cost a b P Q := by
  let R := Sum.elim P Q
  obtain ⟨T,he,h⟩ := greedy Finset.univ R
    (Sum.elim (fun _ => true) (fun _ => false)) (Sum.elim a b) R
    (Sum.rec hp hq) (Sum.rec ha hb)
  refine ⟨T,he,?_⟩
  rw [risk_synth a b P Q hp hq]
  have sq0 : sq (0 : Mat ι) = 0 := by simp [sq]
  unfold R at h
  rw [join_cost a b P Q op oq] at h
  simp only [sub_self, sq0, mul_zero, Finset.sum_const_zero, zero_add,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
  linarith

theorem sandwich (A B : Mat ι) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ea : A = synth a P) (eb : B = synth b Q) :
    ∃ T : Mat ι, Proj T ∧ Eff T ∧ (∀ S, Eff S → risk A B T ≤ risk A B S) ∧
      cost a b P Q / 2 ≤ risk A B T ∧ risk A B T ≤ 4 * cost a b P Q := by
  obtain ⟨T,pr,he,best⟩ := optimum A B hA hB
  refine ⟨T,pr,he,best,?_,?_⟩
  · rw [ea, eb, risk_synth a b P Q hp hq]
    linarith [lower a b P Q ha hb hp hq op oq T he]
  · obtain ⟨S,hs,h⟩ := upper a b P Q ha hb hp hq op oq
    apply le_trans (best S hs)
    rwa [ea, eb]

end QuantumSpectral
