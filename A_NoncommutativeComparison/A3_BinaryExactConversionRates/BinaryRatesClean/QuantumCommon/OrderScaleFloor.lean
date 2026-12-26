import QuantumCommon.OrderSource
import QuantumCommon.OrderScalePower

/-! A single common witness at an attained critical root yields every
integer point below the ray. In particular no initial lengths must be
discarded when taking floors. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y t : ℝ} {n m i j : ℕ}

theorem critical_lattice (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) (heq : x^n = commonRoot A (tiltRow B t)^m)
    (hmem : commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t))
    (hij : n*j ≤ m*i) :
    plainBlocks (crossPair x y) (binaryRows A B) i j := by
  let R := commonRoot A (tiltRow B t)
  have hr : 0 < R := by
    have h₀ : 0 ≤ R := psd_root_nn ha.1 (tiltRow_psd hb.1 _)
    refine lt_of_le_of_ne h₀ fun h => ?_
    change x^n = R^m at heq
    rw [← h,zero_pow hm.ne'] at heq
    exact (pow_pos hx.1 n).ne' heq
  have hR : 0 < R / exp t := div_pos hr (exp_pos t)
  have hr' : y^n = (R / exp t)^m := by
    have hxy : (exp t)^m = x^n / y^n := by
      rw [← exp_nat_mul,← he,exp_nat_mul,exp_log (div_pos hx.1 hy.1),div_pow]
    change x^n = R^m at heq
    rw [div_pow,hxy,← heq,div_div_cancel₀ (pow_pos hx.1 n).ne']
  have hmass : R ≤ sSup (commonTraces A (((R / (R / exp t):ℝ):ℂ) • B)) := by
    rw [div_div_cancel₀ hr.ne']
    exact le_csSup ⟨_,subtrace_le⟩ hmem
  obtain ⟨W,hw,hA,hB⟩ := (weighted_mass_iff ha hb hr hR).mpr hmass
  apply (ordinary_iff_order ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ ha hb i j).mpr
  exact ⟨tpow W j,⟨tpow_psd hw.1 _,by rw [tpow_trace,hw.2,one_pow]⟩,
    scale_power hx hr hw.1 hA heq hm hij,scale_power hy hR hw.1 hB hr' hm hij⟩

theorem critical_floor_all (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hn : 0 < n) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) (heq : x^n = commonRoot A (tiltRow B t)^m)
    (hmem : commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t)) (i : ℕ) :
    plainBlocks (crossPair x y) (binaryRows A B) i ⌊(m:ℝ)/n*i⌋₊ := by
  apply critical_lattice hx hy ha hb hm he heq hmem
  have h := Nat.floor_le (show (0:ℝ) ≤ (m:ℝ)/n*i by positivity)
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)] at h'
  exact_mod_cast h'

theorem critical_floor (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hn : 0 < n) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) (heq : x^n = commonRoot A (tiltRow B t)^m)
    (hmem : commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t)) :
    EventuallyFloor (plainBlocks (crossPair x y) (binaryRows A B)) ((m:ℝ)/n) :=
  ⟨0,fun i _ => critical_floor_all hx hy ha hb hn hm he heq hmem i⟩

end QuantumCommon
