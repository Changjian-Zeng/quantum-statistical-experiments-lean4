import FlagCenter

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


theorem norm_trace_bound (A : Matrix O O ℂ) :
    ‖A‖ ≤ (CFC.abs A).trace.re := by
  have h : 0 ≤ CFC.abs A := by cfc_tac
  have b := trace_bound h.posSemidef (le_refl _)
  have c := CStarAlgebra.norm_le_norm_of_le_of_nonneg b h
  rw [CFC.norm_abs,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).1] at c
  have u : ‖(1 : Matrix O O ℂ)‖ ≤ 1 := by
    cases isEmpty_or_nonempty O
    · rw [Subsingleton.elim (1 : Matrix O O ℂ) 0,norm_zero]
      exact zero_le_one
    rw [norm_one]
  exact c.trans (mul_le_of_le_one_right
    (Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).1 u)

theorem tight_action {M : ℝ → Instrument I O} (tx : X.trace = 1)
    (c : ∀ δ, 0 < δ → (CFC.abs ((M δ).centered X V s - (U-V))).trace.re / 2 ≤ δ)
    (d : ∀ δ, 0 < δ → |(M δ).moment X s| ≤ δ) :
    Tendsto (fun δ => (M δ).shifted X s) (𝓝[>] 0) (𝓝 U) := by
  have z : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have a : Tendsto (fun δ => (M δ).moment X s) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (Real.norm_eq_abs _).trans_le (d δ hδ)
  have b : Tendsto (fun δ => (M δ).centered X V s) (𝓝[>] 0) (𝓝 (U - V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _)
      _ (show Tendsto (fun δ : ℝ => δ*2) (𝓝[>] 0) (𝓝 0) by simpa using z.mul_const 2)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (norm_trace_bound _).trans ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp (c δ hδ))
  have k := b.add (((a.const_mul s).const_add 1).smul (tendsto_const_nhds (x:=V)))
  simpa only [Instrument.centered,fun δ => (M δ).trace_formula X tx s,sub_add_cancel,
    mul_zero,add_zero,one_smul] using k

theorem weak_approx {s : ℝ} (tx : X.trace = 1) (ty : Y.trace = 1)
    (g : WeakAt X Y U V V s) :
    ∃ M : ℝ → Instrument I O,
      (∀ δ, 0 < δ → (M δ).face Y V) ∧
      Tendsto (fun δ => (M δ).shifted X s) (𝓝[>] 0) (𝓝 U) ∧
      Tendsto (fun δ => (M δ).shifted Y (s-1)) (𝓝[>] 0) (𝓝 V) ∧
      (∀ δ, 0 < δ → |(M δ).moment X s| ≤ δ ∧ |(M δ).moment Y (s-1)| ≤ δ) := by
  have u (δ : ℝ) := g (max δ 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  letI : Nonempty (Instrument I O) := ⟨(u 0).choose⟩
  unfold WeakAt at g
  choose! M a b c d e using g
  exact ⟨M,a,tight_action tx b c,tight_action ty d e,fun δ h => ⟨c δ h,e δ h⟩⟩

end SlopeSufficiency
