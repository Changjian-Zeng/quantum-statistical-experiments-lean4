import QuantumCommon.OrderSource
import QuantumCommon.EdgeMass

/-! The lattice comparison does not require a rational slope. At an
attained root it gives all lattice points below the real ray. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {i j : ℕ} {x y t r z : ℝ}

theorem real_lattice_le (hx : x ∈ Set.Ioc (0:ℝ) 1) (hz : 0 < z)
    (he : x = z^r) (hij : (j:ℝ) ≤ r*i) : x^i ≤ z^j := by
  rcases le_total z 1 with h | h
  · rw [he,← Real.rpow_mul_natCast hz.le,← Real.rpow_natCast z j]
    exact Real.rpow_le_rpow_of_exponent_ge hz h hij
  · exact (pow_le_one₀ hx.1.le hx.2).trans (one_le_pow₀ h)

theorem real_lattice_balance (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : log (x/y) = r*t) (heq : x = z^r) : y = (z / exp t)^r := by
  have he' : (exp t)^r = x/y := by
    rw [Real.rpow_def_of_pos (exp_pos t),Real.log_exp,mul_comm,← he,Real.exp_log (div_pos hx hy)]
  rw [Real.div_rpow hz.le (exp_pos t).le,he',← heq,div_div_cancel₀ hx.ne']

omit [Fintype I] [DecidableEq I] in
private theorem real_trim {W : Sq I} (hw : W.PosSemidef) (hx : x ≤ y)
    (h : (A - (y:ℂ) • W).PosSemidef) : (A - (x:ℂ) • W).PosSemidef := by
  have h' := hw.smul (show (0:ℂ) ≤ ((y-x:ℝ):ℂ) by exact_mod_cast (sub_nonneg.mpr hx))
  rw [Complex.ofReal_sub,sub_smul] at h'
  simpa only [sub_add_sub_cancel] using h.add h'

theorem real_mass_lattice (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hz : 0 < z)
    (he : log (x/y) = r*t) (heq : x = z^r)
    (hij : (j:ℝ) ≤ r*i) (hm : z^j ≤ maximalMass A (tiltRow B t) j) :
    plainBlocks (crossPair x y) (binaryRows A B) i j := by
  have hz' := div_pos hz (exp_pos t)
  have hey := real_lattice_balance hx.1 hy.1 hz he heq
  have es : exp (j*t) = z^j / (z/exp t)^j := by
    rw [Real.exp_nat_mul,div_pow,div_div_cancel₀ (pow_pos hz j).ne']
  change z^j ≤ sSup (commonTraces (tpow A j) (tpow (tiltRow B t) j)) at hm
  rw [tiltRow_tpow,tiltRow,es] at hm
  obtain ⟨W,hw,hA,hB⟩ := (weighted_mass_psd_iff (tpow_psd ha.1 j) (tpow_psd hb.1 j)
    (pow_pos hz j) (pow_pos hz' j)).mpr hm
  exact ordinary_from_order ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ ha hb hw
    (real_trim hw.1 (real_lattice_le hx hz heq hij) hA)
    (real_trim hw.1 (real_lattice_le hy hz' hey hij) hB)

theorem real_critical_lattice (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (heq : x = commonRoot A (tiltRow B t)^r)
    (hmem : commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t))
    (hij : (j:ℝ) ≤ r*i) : plainBlocks (crossPair x y) (binaryRows A B) i j := by
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonRoot A (tiltRow B t) := by
    refine lt_of_le_of_ne (psd_root_nn ha.1 hb') fun h => ?_
    rw [← h,Real.zero_rpow hr.ne'] at heq
    exact hx.1.ne' heq
  exact real_mass_lattice hx hy ha hb hp he heq hij
    (mass_of_root_witness ha.1 hb' hmem j).ge

end QuantumCommon
