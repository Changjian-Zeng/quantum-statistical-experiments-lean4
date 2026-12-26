import QuantumSpectral.Chart

/-! Uniform positive lower bounds for the two corner charts on the whole column ball. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {P Z : Space (m+1)}

theorem slope_pos (hm : 0 < m) : 0 < slope m := by
  unfold slope
  positivity

theorem slope_le_quarter (hm : 0 < m) : slope m ≤ 1/4 := by
  have t : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [slope, ← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem Corner.pos (s : Corner P) : P.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose P
  rwa [s.star,s.idem] at h

theorem Corner.compl (s : Corner P) : (1-P).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,s.star,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul,s.idem,sub_self,sub_zero] at h

theorem column_trace (hz : Z ∈ columnBall P) : Z.trace = 0 := by
  calc
    _ = (Z*P).trace := congrArg trace hz.2.1.symm
    _ = _ := by rw [trace_mul_comm,hz.1,trace_zero]

theorem column_lower (s : Corner P) (hz : Z ∈ columnBall P) :
    (1 + (Z + Zᴴ)).PosSemidef := by
  have t := (posSemidef_self_mul_conjTranspose (P+Z)).add (Matrix.le_iff.mp hz.2.2)
  have k : P*Zᴴ = Zᴴ := by
    have l := congrArg conjTranspose hz.2.1
    rwa [conjTranspose_mul,s.star] at l
  rw [conjTranspose_add,s.star,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,s.idem,
    k,hz.2.1] at t
  convert t using 1
  abel

private theorem chart_lower (s : Corner P) (hz : Z ∈ columnBall P)
    {u t v : ℝ} (ht : 0 ≤ t) (hu : 2*t ≤ u) (hv : 2*t ≤ v) :
    t • (1 : Space (m+1)) ≤ u • P + t • (Z + Zᴴ) + v • (1-P) := by
  have h := ((s.pos.smul (sub_nonneg.mpr hu)).add (s.compl.smul (sub_nonneg.mpr hv))).add
    ((column_lower s hz).smul ht)
  apply Matrix.le_iff.mpr
  convert h using 1
  module

theorem chartAlt_lower (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    (slope m / 2) • (1 : Space (m+1)) ≤ chartAlt P Z := by
  apply chart_lower s hz
  · exact (half_pos (slope_pos hm)).le
  · linarith [slope_le_quarter hm]
  · linarith [slope_pos hm]

theorem chartNull_lower (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    slope m • (1 : Space (m+1)) ≤ chartNull P Z := by
  apply chart_lower s hz (slope_pos hm).le
  · linarith [slope_le_quarter hm]
  · exact le_rfl

private theorem chart_positive {X : Space (m+1)} {t : ℝ} (ht : 0 < t)
    (h : t • (1 : Space (m+1)) ≤ X) : X.PosDef := by
  have k := (PosDef.one.smul ht).add_posSemidef (Matrix.le_iff.mp h)
  rwa [add_sub_cancel] at k

theorem chartAlt_unit (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    IsUnit (chartAlt P Z) :=
  (chart_positive (half_pos (slope_pos hm)) (chartAlt_lower hm s hz)).isUnit

theorem chartNull_unit (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    IsUnit (chartNull P Z) :=
  (chart_positive (slope_pos hm) (chartNull_lower hm s hz)).isUnit

private theorem chart_trace (s : Corner P) (hz : Z ∈ columnBall P)
    {u t v : ℝ} (h : u + v * m = 1) :
    (u • P + t • (Z + Zᴴ) + v • (1-P)).trace = 1 := by
  rw [trace_add,trace_add,trace_smul,trace_smul,trace_smul,trace_sub,trace_one,
    s.tr,trace_add,trace_conjTranspose,column_trace hz]
  simp [Complex.real_smul]
  exact_mod_cast h

theorem chartAlt_state (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    chartAlt P Z ∈ flatStates (m+1) := by
  refine ⟨(chart_positive (half_pos (slope_pos hm)) (chartAlt_lower hm s hz)).posSemidef,
    chart_trace s hz ?_⟩
  have k : (m:ℝ) ≠ 0 := by positivity
  unfold slope
  field_simp
  ring

theorem chartNull_state (hm : 0 < m) (s : Corner P) (hz : Z ∈ columnBall P) :
    chartNull P Z ∈ flatStates (m+1) := by
  refine ⟨(chart_positive (slope_pos hm) (chartNull_lower hm s hz)).posSemidef,
    chart_trace s hz ?_⟩
  have k : (m:ℝ) ≠ 0 := by positivity
  unfold slope
  field_simp
  ring

end QuantumSpectral

#print axioms QuantumSpectral.slope_pos
#print axioms QuantumSpectral.slope_le_quarter
#print axioms QuantumSpectral.Corner.pos
#print axioms QuantumSpectral.Corner.compl
#print axioms QuantumSpectral.column_trace
#print axioms QuantumSpectral.column_lower
#print axioms QuantumSpectral.chartAlt_lower
#print axioms QuantumSpectral.chartNull_lower
#print axioms QuantumSpectral.chartAlt_unit
#print axioms QuantumSpectral.chartNull_unit
#print axioms QuantumSpectral.chartAlt_state
#print axioms QuantumSpectral.chartNull_state
