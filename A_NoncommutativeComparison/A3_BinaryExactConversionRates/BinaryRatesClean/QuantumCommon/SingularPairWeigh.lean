import QuantumCommon.ScaleBlock

/-! Compactness of the common-substate interval gives exact attainment,
including on a singular face. Normalization then identifies the weighted
one-state feasibility condition with one scaled common mass. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y : ℝ}

theorem common_trace_compact (A B : Sq I) : IsCompact (commonTraces A B) := by
  let K := Set.Icc (0 : Sq I) A ∩ Set.Iic B
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0 : Sq I) ‖A‖).of_isClosed_subset
      (isClosed_Icc.inter isClosed_Iic)
    intro Z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hz.1.2 hz.1.1
  have he : commonTraces A B = (fun Z : Sq I => Z.trace.re) '' K := by
    ext z
    constructor
    · rintro ⟨Z,hz,h₁,h₂,rfl⟩
      exact ⟨Z,⟨⟨hz.nonneg,Matrix.le_iff.mpr h₁⟩,Matrix.le_iff.mpr h₂⟩,rfl⟩
    · rintro ⟨Z,⟨⟨hz,h₁⟩,h₂⟩,rfl⟩
      exact ⟨Z,Matrix.nonneg_iff_posSemidef.mp hz,Matrix.le_iff.mp h₁,Matrix.le_iff.mp h₂,rfl⟩
  rw [he]
  exact hk.image (Complex.continuous_re.comp continuous_id.matrix_trace)

theorem common_trace_max (ha : A.PosSemidef) (hb : B.PosSemidef) :
    IsGreatest (commonTraces A B) (sSup (commonTraces A B)) :=
  ⟨(common_trace_compact A B).sSup_mem ⟨_,common_has_zero ha hb⟩,
    fun _ h => le_csSup ⟨_,subtrace_le⟩ h⟩

omit [Fintype I] [DecidableEq I] in
private theorem scaled_second {W : Sq I} (hx : 0 < x) (hy : 0 < y) :
    (B - (y:ℂ) • W).PosSemidef ↔
      ((((x / y : ℝ) : ℂ) • B) - (x:ℂ) • W).PosSemidef := by
  constructor
  · intro h
    have hp := h.smul (show (0:ℂ) ≤ ((x / y : ℝ) : ℂ) by exact_mod_cast (div_pos hx hy).le)
    rwa [smul_sub,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hy.ne'] at hp
  · intro h
    have hp := h.smul (show (0:ℂ) ≤ ((y / x : ℝ) : ℂ) by exact_mod_cast (div_pos hy hx).le)
    have he : y/x * (x/y) = 1 := by field_simp
    rwa [smul_sub,smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
      he,Complex.ofReal_one,one_smul,div_mul_cancel₀ _ hx.ne'] at hp

theorem weighted_mass_psd_iff (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hx : 0 < x) (hy : 0 < y) :
    (∃ W : Sq I, IsQuantumState W ∧ (A - (x : ℂ) • W).PosSemidef ∧
      (B - (y : ℂ) • W).PosSemidef) ↔
    x ≤ sSup (commonTraces A (((x / y : ℝ) : ℂ) • B)) := by
  let D := ((x / y : ℝ) : ℂ) • B
  have hd : D.PosSemidef := hb.smul
    (show (0:ℂ) ≤ ((x / y : ℝ) : ℂ) by exact_mod_cast (div_pos hx hy).le)
  have hm := common_trace_max ha hd
  constructor
  · rintro ⟨W,hw,hwA,hwB⟩
    exact hm.2 ⟨(x:ℂ) • W, hw.1.smul (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx.le),
      hwA,(scaled_second hx hy).mp hwB,by rw [trace_smul,hw.2,smul_eq_mul,mul_one,Complex.ofReal_re]⟩
  · intro h
    let r := sSup (commonTraces A D)
    have hr : 0 < r := hx.trans_le h
    obtain ⟨Z,hz,h₁,h₂,he⟩ := hm.1
    have ht : (r:ℂ) = Z.trace :=
      Complex.ext he (Complex.nonneg_iff.mp hz.trace_nonneg).2
    let W := ((r⁻¹:ℝ):ℂ) • Z
    have hw : W.PosSemidef := hz.smul
      (show (0:ℂ) ≤ ((r⁻¹:ℝ):ℂ) by exact_mod_cast (inv_pos.mpr hr).le)
    have hw' : W.trace = 1 := by
      rw [show W = ((r⁻¹:ℝ):ℂ) • Z from rfl,trace_smul,smul_eq_mul,← ht,
        ← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne',Complex.ofReal_one]
    have hz' : (r:ℂ) • W = Z := by
      rw [show W = ((r⁻¹:ℝ):ℂ) • Z from rfl,smul_smul,← Complex.ofReal_mul,
        mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_smul]
    have he' : (Z - (x:ℂ) • W).PosSemidef := by
      have hd' := hw.smul (show (0:ℂ) ≤ ((r-x:ℝ):ℂ) by
        exact_mod_cast (sub_nonneg.mpr (show x ≤ r from h)))
      rwa [Complex.ofReal_sub,sub_smul,hz'] at hd'
    have hwA := h₁.add he'
    have hwD := h₂.add he'
    rw [sub_add_sub_cancel] at hwA hwD
    exact ⟨W,⟨hw,hw'⟩,hwA,(scaled_second hx hy).mpr hwD⟩

theorem weighted_mass_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hx : 0 < x) (hy : 0 < y) :
    (∃ W : Sq I, IsQuantumState W ∧ (A - (x : ℂ) • W).PosSemidef ∧
      (B - (y : ℂ) • W).PosSemidef) ↔
    x ≤ sSup (commonTraces A (((x / y : ℝ) : ℂ) • B)) :=
  weighted_mass_psd_iff ha.1 hb.1 hx hy

end QuantumCommon
