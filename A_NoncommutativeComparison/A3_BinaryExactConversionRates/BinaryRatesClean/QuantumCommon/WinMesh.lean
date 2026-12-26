import QuantumCommon.WinSlope
import QuantumCommon.WinNet
import QuantumCommon.WinMomentMap

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I U V : Type} [Fintype U] [Fintype V]
    {P : U → Sq I} {Q : V → Sq I} {x : U → ℝ} {y : V → ℝ}
    {c d s r : ℝ}

omit [Fintype U] in
theorem winMesh_gap (T : Finset U) (x y : U → ℝ) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, x i < y i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, ∀ s t : ℝ, s ∈ Set.Icc (-1:ℝ) 1 →
      |s-t| < δ → winSlope (x i) s ≤ winSlope (y i) t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,he,h'⟩ := winSlope_gap (hx i) (hy i)
    refine ⟨min d e,lt_min hd he,fun j hj s t hs hst => ?_⟩
    rw [lt_min_iff] at hst
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h' s t hs hst.2
    · exact h j hj s t hs hst.1

theorem winMesh_eval (P : U → Sq I) (hx : ∀ i, 0 < x i) (hd : 0 < d) (hs : s ≠ 0) :
    binEval P (fun i => winSlope (d*(x i)⁻¹) s) =
      (-s⁻¹) • (∑ i, P i) + (s⁻¹*d^s) • binEval P (fun i => x i ^ (-s)) := by
  rw [← binEval_affine]
  congr 1
  funext i
  rw [winSlope,ite_eq_right hs,Real.mul_rpow hd.le (inv_nonneg.mpr (hx i).le),
    Real.inv_rpow (hx i).le,Real.rpow_neg (hx i).le]
  ring

def WinSample (P : U → Sq I) (Q : V → Sq I) (x : U → ℝ) (y : V → ℝ) (c s : ℝ) : Prop :=
  (s⁻¹ • (binEval P (fun i => x i ^ (-s)) -
    (c^(-s)) • binEval Q (fun j => y j ^ (-s)))).PosSemidef

theorem winMesh_iff (ht : ∑ i, P i = ∑ j, Q j) (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j) (hc : 0 < c) (hd : 0 < d) (hs : s ≠ 0) :
    WinSample P Q x y c s ↔
      (binEval P (fun i => winSlope (d*(x i)⁻¹) s) -
       binEval Q (fun j => winSlope (d*c⁻¹*(y j)⁻¹) s)).PosSemidef := by
  rw [winMesh_eval P hx hd hs,winMesh_eval Q hy (by positivity) hs,ht,add_sub_add_left_eq_sub,
    Real.mul_rpow hd.le (inv_nonneg.mpr hc.le),Real.inv_rpow hc.le,← Real.rpow_neg hc.le,
    ← mul_assoc, mul_smul _ (c^(-s)),← smul_sub, mul_comm s⁻¹, mul_smul]
  constructor
  · intro h
    unfold WinSample at h
    exact h.smul (Real.rpow_pos_of_pos hd s).le
  · intro h
    have hp := Real.rpow_pos_of_pos hd s
    have h' := h.smul (inv_pos.mpr hp).le
    rw [inv_smul_smul₀ hp.ne'] at h'
    exact h'

end QuantumCommon
