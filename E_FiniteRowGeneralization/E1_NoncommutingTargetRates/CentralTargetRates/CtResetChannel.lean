import CtResetLaw

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

variable {p : T → (Unit ⊕ T) → ℝ} {A ρ : T → Sq J} {α d C : ℝ} {E : Sq J}

theorem reset_control (A : T → Sq J) (ha : ∀ i, IsQuantumState (A i))
    (p : T → (Unit ⊕ T) → ℝ) (W : (Unit ⊕ T) → Sq J)
    (hw : ∀ t, IsQuantumState (W t)) :
    Exact (fun i => diagLaw (p i) ⊗ₖ A i) (fun i => ∑ t, (p i t : ℂ) • W t) := by
  choose L hL using (fun t => constant_state_channel J (W t) (hw t))
  obtain ⟨Φ,hΦ⟩ := RowLists.controlled L
  refine exact_trans (factor_swap (fun i => diagLaw (p i)) A) ⟨Φ,fun i => ?_⟩
  rw [hΦ]
  simp only [diagLaw,diagonal_apply_eq,hL,(ha i).2,one_smul]

omit [Fintype J] [DecidableEq J] in
theorem reset_sum (hp : ∀ i, ∑ t, p i t = 1) (hu : IsUnit (Win p).det)
    (τ : Sq J) (R : T → Sq J) (α : ℝ) (i : T) :
    (∑ t, (p i t : ℂ) • (τ + α⁻¹ •
        Sum.elim (fun _ : Unit => (0 : Sq J)) (reportMix (Win p)⁻¹ R) t)) =
      τ + α⁻¹ • R i := by
  simp only [smul_add,sum_add_distrib,← sum_smul,← Complex.ofReal_sum,hp,Complex.ofReal_one,one_smul]
  congr 1
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [Sum.elim_inl,smul_zero,zero_add,Sum.elim_inr,smul_comm _ α⁻¹,← smul_sum]
  have he : reportMix (Win p) (reportMix (Win p)⁻¹ R) = R := by
    rw [report_mix_mul,Matrix.mul_nonsing_inv _ hu,report_mix_id]
  exact congrArg (α⁻¹ • ·) (congrFun he i)

theorem residual_preparation (hA : ∀ i, IsQuantumState (A i)) (R : T → Sq J)
    (hp : ∀ i, ∑ t, p i t = 1) (hu : IsUnit (Win p).det)
    (hC : 0 < C) (hP : ∀ t, ∑ i, ‖(Win p)⁻¹ t i‖ ≤ C)
    (hd : 0 < d) (ha : 0 < α) (hs : Eᴴ = E) (he : E * E = E)
    (hτ : IsQuantumState (d⁻¹ • E)) (h : ∀ i, ‖R i‖ ≤ α/(d*C))
    (hr : ∀ i, (R i).IsHermitian) (ht : ∀ i, (R i).trace = 0)
    (hf : ∀ i, E * R i = R i) :
    Exact (fun i => diagLaw (p i) ⊗ₖ A i) (fun i => d⁻¹ • E + α⁻¹ • R i) := by
  let W (t : Unit ⊕ T) := d⁻¹ • E + α⁻¹ •
    Sum.elim (fun _ : Unit => (0 : Sq J)) (reportMix (Win p)⁻¹ R) t
  have hw : ∀ t, IsQuantumState (W t) := by
    rintro (z|t)
    · simpa only [W,Sum.elim_inl,smul_zero,add_zero] using hτ
    · exact reset_state _ R hC hd ha hs he hτ hP h hr ht hf t
  obtain ⟨Φ,hΦ⟩ := reset_control A hA p W hw
  exact ⟨Φ,fun i => (hΦ i).trans (reset_sum hp hu _ _ _ i)⟩

theorem reset_absorption (D G : CPTPMap J J) (hA : ∀ i, IsQuantumState (A i))
    (hρ : ∀ i, IsQuantumState (ρ i)) (hp : ∀ i, ∑ t, p i t = 1) (hu : IsUnit (Win p).det)
    (hC : 0 < C) (hP : ∀ t, ∑ i, ‖(Win p)⁻¹ t i‖ ≤ C)
    (hd : 0 < d) (ha : 0 < α) (ha' : α ≤ 1) (hs : Eᴴ = E) (he : E * E = E)
    (hτ : IsQuantumState (d⁻¹ • E))
    (hD : ∀ B : Sq J, D.apply B =
      (1-α) • G.apply B + α • (B.trace • (d⁻¹ • E)))
    (hf : ∀ i, E * (D.apply (ρ i) - D.apply (A i)) = D.apply (ρ i) - D.apply (A i))
    (h : ∀ i, ‖D.apply (ρ i) - D.apply (A i)‖ ≤ α/(d*C)) :
    Exact (fun i => diagLaw (p i) ⊗ₖ A i) (fun i => D.apply (ρ i)) := by
  let R (i : T) := D.apply (ρ i) - D.apply (A i)
  have hr i : (R i).IsHermitian := (D.apply_isHermitian (hρ i).1.isHermitian).sub
    (D.apply_isHermitian (hA i).1.isHermitian)
  have ht i : (R i).trace = 0 := by
    rw [show R i = _ from rfl,trace_sub,D.apply_trace,D.apply_trace,(hρ i).2,(hA i).2,sub_self]
  obtain ⟨Φ,hΦ⟩ := residual_preparation hA R hp hu hC hP hd ha hs he hτ h hr ht hf
  have hh : Exact (fun i => diagLaw (p i) ⊗ₖ A i) (fun i => G.apply (A i)) := by
    apply exact_trans (factor_swap _ _)
    refine exact_trans (exact_drop A (fun i => diagLaw (p i)) ?_) ⟨G,fun i => rfl⟩
    intro i
    rw [diagLaw,trace_diagonal,← Complex.ofReal_sum,hp,Complex.ofReal_one]
  obtain ⟨Ψ,hΨ⟩ := hh
  obtain ⟨L,hL⟩ := RowEmission.combine Ψ Φ (sub_nonneg.mpr ha') ha.le (sub_add_cancel _ _)
  refine ⟨L,fun i => ?_⟩
  rw [hL,hΨ,hΦ]
  dsimp only
  rw [smul_add,smul_inv_smul₀ ha.ne',← add_assoc]
  have h₀ := hD (A i)
  rw [(hA i).2,one_smul] at h₀
  rw [← h₀]
  exact add_sub_cancel _ _

end CentralTargetRates
