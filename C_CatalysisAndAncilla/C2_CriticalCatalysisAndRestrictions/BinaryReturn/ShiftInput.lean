import ShiftInterior
import ShiftDefect

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {P Z : Matrix O O ℂ} {α : ℝ}

theorem projected_raw (M : Instrument I O) (f : Frame U V P) (hv : V.PosSemidef)
    (tv : V.trace = 1) (h : 0 ≤ α) :
    raw X Y (incident M α) (projected M P V X α) (projected M P V Y α) := by
  intro i
  have a := (compress_piece (X:=X) (Y:=Y) f hv tv (M.K i)).smul h
  by_cases b : 0 ≤ M.move i
  · simp only [incident,projected,orient,b,ite_true]
    exact ⟨a,Piece.zero⟩
  simp only [incident,projected,orient,b,ite_false]
  exact ⟨Piece.zero,a⟩

omit [DecidableEq O] in
theorem projected_support (M : Instrument I O) (X : Matrix I I ℂ) (α : ℝ)
    (f : ∀ i, InFace Z (compress P V (M.branch X i))) :
    SupportedBy (projected M P V X α) Z := by
  intro i
  have z : InFace Z 0 := fun A _ => Matrix.mul_zero A
  have a : InFace Z (α • compress P V (M.branch X i)) := by
    intro A h
    rw [Matrix.mul_smul,f i _ h,smul_zero]
  by_cases b : 0 ≤ M.move i
  · simpa only [projected,orient,b,ite_true] using And.intro a z
  simpa only [projected,orient,b,ite_false] using And.intro z a

omit [DecidableEq O] in
theorem projected_flow_limit {M : ℝ → Instrument I O} (P : Matrix O O ℂ) (tv : V.trace = 1)
    (α : ℝ) (m : ∀ δ, 0 < δ → |(M δ).moment X s| ≤ δ)
    {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    Tendsto (fun δ => (projected (M δ) P V X α).flow (fun i => |(M δ).move i|) s c γ)
      (𝓝[>] 0) (𝓝 (offset s c γ 0)) := by
  have z : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have a : Tendsto (fun δ => (M δ).moment X s) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (Real.norm_eq_abs _).trans_le (m δ hδ)
  simp only [Jet.flow,projected_moment _ _ tv]
  have h := offset_continuous (continuous_const (y:=s)) continuous_id γ hc
  simpa only [mul_zero,Function.comp_def,id_eq] using h.continuousAt.tendsto.comp (a.const_mul α)

end SlopeSufficiency
