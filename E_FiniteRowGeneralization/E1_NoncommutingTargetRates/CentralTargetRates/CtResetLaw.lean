import CtResetOrder

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

open Filter Topology

theorem invertible_report {I : Type} [Fintype I] [DecidableEq I] {X : T → Sq I}
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → (Unit ⊕ T) → ℝ, BasisLaw X p ∧
      Exact (fun i => tensorPowerMat (X i) b) (fun i => diagLaw (p i)) ∧
      IsUnit (Win p).det ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∑ i, ‖(Win p)⁻¹ t i‖ ≤ C := by
  obtain ⟨m,hm⟩ := law_exists X
  have h : ∀ᶠ u in 𝓝[>] (0:ℝ), IsUnit (Win (Blend m u)).det := by
    have ht : Tendsto (fun u : ℝ => (u,(0:ℝ),(0 : T → Sq I))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.prodMk continuous_const).tendsto _)
    exact ht.eventually (win_unit (J := I) m)
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hu₀,hu₁⟩ := (h.and (h₀.and h₁)).exists
  let p := Blend m u
  have hp : BasisLaw X p := blend_law hm ⟨hu₀,hu₁.le⟩
  obtain ⟨b,hb,he⟩ := law_prepared hx hi hp
  obtain ⟨B,hB⟩ := (Set.finite_range fun t => ∑ i, ‖(Win p)⁻¹ t i‖).bddAbove
  exact ⟨b,hb,p,hp,he,hu,max 1 B,le_max_left _ _,
    fun t => (hB (Set.mem_range_self t)).trans (le_max_right _ _)⟩

omit [DecidableEq T] in
theorem weighted_residual_bound (P : Matrix T T ℝ) (R : T → Sq J) {C d α : ℝ}
    (hC : 0 < C) (hd : 0 < d) (ha : 0 < α) (hP : ∀ t, ∑ i, ‖P t i‖ ≤ C)
    (h : ∀ i, ‖R i‖ ≤ α/(d*C)) (t : T) : ‖α⁻¹ • reportMix P R t‖ ≤ d⁻¹ := by
  have h₁ : ‖reportMix P R t‖ ≤ C * (α/(d*C)) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hP t)
      (by positivity : 0 ≤ α/(d*C)))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  rw [norm_smul,norm_inv,Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ α⁻¹)).trans ?_
  exact le_of_eq (by field_simp)

omit [DecidableEq T] in
theorem reset_state (P : Matrix T T ℝ) (R : T → Sq J)
    {C d α : ℝ} {E : Sq J} (hC : 0 < C) (hd : 0 < d) (ha : 0 < α)
    (hs : Eᴴ = E) (he : E * E = E) (hτ : IsQuantumState (d⁻¹ • E))
    (hP : ∀ t, ∑ i, ‖P t i‖ ≤ C) (h : ∀ i, ‖R i‖ ≤ α/(d*C))
    (hr : ∀ i, (R i).IsHermitian) (ht : ∀ i, (R i).trace = 0)
    (hf : ∀ i, E * R i = R i) (t : T) :
    IsQuantumState (d⁻¹ • E + α⁻¹ • reportMix P R t) := by
  constructor
  · apply relative_positive hs he _ _ (weighted_residual_bound P R hC hd ha hP h t)
    · change (α⁻¹ • reportMix P R t)ᴴ = _
      simp only [reportMix,conjTranspose_sum,conjTranspose_smul,(hr _).eq,star_trivial,
        Complex.star_def,Complex.conj_ofReal]
    · simp only [reportMix,Matrix.mul_smul,Matrix.mul_sum,hf]
  · rw [trace_add,hτ.2]
    simp [reportMix,trace_smul,trace_sum,ht]

end CentralTargetRates
