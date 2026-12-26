import QuantumCommon.MaskRealBase
import QuantumCommon.SingularPairWeigh
import QuantumCommon.EdgeRegionScalar

/-! A positive joint conversion is tested at every real tilt, using
one and the same auxiliary pair. Strictly interior orders give
exponential bounds on both tails of the input mass. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
  {A B : Sq I} {C D : Sq J} {K L : Sq κ}

omit [Fintype I] in
private theorem real_rescale {x c : ℝ} {W : Sq I}
    (hc : 0 < c) (hx : 0 < x) (ha : (A - (x:ℂ) • W).PosSemidef) :
    ((((c/x : ℝ):ℂ) • A) - (c:ℂ) • W).PosSemidef := by
  have h := ha.smul (show (0:ℂ) ≤ ((c/x:ℝ):ℂ) by exact_mod_cast (div_pos hc hx).le)
  rwa [smul_sub,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hx.ne'] at h

omit [Fintype I] [Fintype κ] in
private theorem real_tensor_scale (A : Sq I) (K : Sq κ) {u t v : ℝ}
    (h : u * exp t = exp v) :
    ((u:ℂ) • A) ⊗ₖ tiltRow K t = tiltRow (A ⊗ₖ K) v := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [tiltRow,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
    ← h,Complex.ofReal_mul]
  ring

private theorem real_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s t : ℝ) :
    0 < edgeSeg x y s ∧
    edgeSeg x y s / x * exp (s*t) = exp (s*(t - log (x/y))) ∧
    edgeSeg x y s / y * exp ((s-1)*t) = exp ((s-1)*(t - log (x/y))) := by
  rw [edgeSeg,ite_eq_left (And.intro hx hy),
    show log (y/x) = -log (x/y) by rw [log_div hy.ne' hx.ne',log_div hx.ne' hy.ne']; ring]
  refine ⟨mul_pos hx (exp_pos _),?_,?_⟩
  · rw [mul_div_cancel_left₀ _ hx.ne',← exp_add]
    congr 1
    ring
  · rw [show x * exp (s * -log (x/y)) / y =
        exp (log (x/y)) * exp (s * -log (x/y)) by
          rw [exp_log (div_pos hx hy)]; ring,
        ← exp_add,← exp_add]
    congr 1
    ring

theorem real_lower (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : PositiveExact (binaryRows (A ⊗ₖ K) (B ⊗ₖ L)) (binaryRows (C ⊗ₖ K) (D ⊗ₖ L)))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {W : Sq I} (hw : IsQuantumState W)
    (ha : (A - (x:ℂ) • W).PosSemidef) (hb : (B - (y:ℂ) • W).PosSemidef) (s t : ℝ) :
    edgeSeg x y s * realMass K L s t ≤
      realMass (C ⊗ₖ K) (D ⊗ₖ L) s (t - Real.log (x/y)) := by
  classical
  obtain ⟨hc,hu,hv⟩ := real_shift hx hy s t
  let c := edgeSeg x y s
  have hmem : c ∈ commonTraces (((c/x:ℝ):ℂ) • A) (((c/y:ℝ):ℂ) • B) := by
    refine ⟨(c:ℂ) • W,hw.1.smul (show (0:ℂ) ≤ (c:ℂ) by exact_mod_cast hc.le),
      real_rescale hc hx ha,real_rescale hc hy hb,?_⟩
    rw [trace_smul,hw.2,smul_eq_mul,mul_one,Complex.ofReal_re]
  have haux : realMass K L s t ∈ commonTraces (tiltRow K (s*t)) (tiltRow L ((s-1)*t)) :=
    (common_trace_max (tiltRow_psd hk.1 _) (tiltRow_psd hl.1 _)).1
  have hsrc := common_kron_mem hmem haux
  rw [real_tensor_scale A K hu,real_tensor_scale B L hv] at hsrc
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨h₁,h₂⟩ := (binary_joint_iff Φ.act _ _ _ _).mp hΦ
  have he (u v : ℝ) :
      PositiveExact (binaryRows (tiltRow (A ⊗ₖ K) u) (tiltRow (B ⊗ₖ L) v))
        (binaryRows (tiltRow (C ⊗ₖ K) u) (tiltRow (D ⊗ₖ L) v)) := by
    refine ⟨Φ,(binary_joint_iff _ _ _ _ _).mpr ?_⟩
    simp only [tiltRow,map_smul,h₁,h₂,and_self]
  exact le_csSup ⟨_,subtrace_le⟩ (trace_set_mono (he _ _) hsrc)

theorem realMass_bound (hk : IsQuantumState K) (hl : IsQuantumState L) (s t : ℝ) :
    realMass K L s t ≤ min (exp (s*t)) (exp ((s-1)*t)) := by
  classical
  have h := (common_trace_max (tiltRow_psd hk.1 (s*t)) (tiltRow_psd hl.1 ((s-1)*t))).1
  have h₁ := subtrace_le h
  have h₂ : realMass K L s t ≤ (tiltRow L ((s-1)*t)).trace.re := by
    apply subtrace_le (B := tiltRow K (s*t))
    obtain ⟨Z,hz,ha,hb,he⟩ := h
    exact ⟨Z,hz,hb,ha,he⟩
  change realMass K L s t ≤ (tiltRow K (s*t)).trace.re at h₁
  rw [tiltRow,trace_smul,hk.2,smul_eq_mul,mul_one,Complex.ofReal_re] at h₁
  rw [tiltRow,trace_smul,hl.2,smul_eq_mul,mul_one,Complex.ofReal_re] at h₂
  exact le_min h₁ h₂

theorem real_decay (hk : IsQuantumState K) (hl : IsQuantumState L)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hh : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin) :
    0 < realMass K L s 0 ∧
    (∃ R : ℝ, ∀ t, R ≤ |t| → realMass K L s t ≤ realMass K L s 0 / 2) ∧
    ∀ t, realMass K L s t ≤ 1 := by
  classical
  obtain ⟨c,hc,he⟩ := (positive_common_iff hk.1 hl.1).mpr hh
  have h₀ : 0 < realMass K L s 0 := by
    simpa [realMass,tiltRow] using hc.trans_le (le_csSup ⟨_,subtrace_le⟩ he)
  have hu := realMass_bound hk hl s
  refine ⟨h₀,?_,?_⟩
  · let a := realMass K L s 0 / 2
    have hp : 0 < a := half_pos h₀
    refine ⟨max (-log a / s) (-log a / (1-s)),?_⟩
    intro t ht
    have h := max_le_iff.mp ht
    change realMass K L s t ≤ a
    apply (hu t).trans
    rcases le_total t 0 with hneg|hpos
    · apply min_le_of_left_le
      rw [← exp_log hp, exp_le_exp]
      have h' := (div_le_iff₀ hs.1).mp h.1
      rw [abs_of_nonpos hneg] at h'
      linarith
    · apply min_le_of_right_le
      rw [← exp_log hp, exp_le_exp]
      have h' := (div_le_iff₀ (sub_pos.mpr hs.2)).mp h.2
      rw [abs_of_nonneg hpos] at h'
      linarith
  · intro t
    apply (hu t).trans
    rcases le_total t 0 with hneg|hpos
    · exact min_le_of_left_le (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1.le hneg))
    · exact min_le_of_right_le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2.le) hpos))

end QuantumCommon
