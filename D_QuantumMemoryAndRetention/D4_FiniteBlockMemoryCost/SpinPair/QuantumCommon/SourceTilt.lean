import QuantumCommon.EnergyMass
import QuantumCommon.EnergyShift

/-! An exact change of spectral parameter, including the multiplicity at every block. -/
noncomputable section
namespace QuantumCommon
open Real

def sourceLine (p q r a b e : ℝ) :=
  a*(log (1-r)-log (1-p)) + b*(log (1-r)-log (1-q)) + e

variable {p q r a b e ℓ : ℝ} {m j : ℕ}

theorem source_energy_floor (hm : 0 < m) (hj : 2*j ≤ m) (hr : 0 < r) (hr' : r < 1/2) :
    -log (√m) ≤ spinEnergy r m j := by
  have hz : spinWeight r m j 0 ≤ 1 := by
    rw [← spin_mass r m]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k => ∑ i : Fin (m-2*k+1), spinWeight r m k i)
      (fun k hk => Finset.sum_nonneg fun i _ => (spin_weight_pos hr hr'
        (by rw [Finset.mem_range] at hk; omega) (Nat.le_of_lt_succ i.isLt)).le)
      (show j ∈ Finset.range (m/2+1) by rw [Finset.mem_range]; omega))
    exact Finset.single_le_sum (f := fun i : Fin (m-2*j+1) => spinWeight r m j i)
      (fun i _ => (spin_weight_pos hr hr' hj (Nat.le_of_lt_succ i.isLt)).le)
      (Finset.mem_univ (0 : Fin (m-2*j+1)))
  rw [spin_weight_energy hr hr' hm hj (Nat.zero_le _), Nat.cast_zero, mul_zero, add_zero,
    div_le_iff₀ (by positivity), one_mul] at hz
  have h := Real.log_le_log (Real.exp_pos _) hz
  rw [Real.log_exp] at h
  linarith only [h]

private theorem source_energy_linear (hj : 2*j ≤ m) (hp : 0 < p) (hp' : p < 1/2) :
    spinEnergy p m j =
      -log ((m.choose j:ℝ) - (if j = 0 then 0 else (m.choose (j-1):ℝ))) -
      log (√m) - (m:ℝ)*log (1-p) + (j:ℝ)*spinSlope p := by
  have hq : 0 < 1-p := by linarith
  have hu := spin_mult_pos hj
  rw [spinEnergy, spinWeight, Nat.add_zero, Nat.sub_zero,
    Real.log_mul (mul_pos hu (pow_pos hq _)).ne' (pow_pos hp _).ne',
    Real.log_mul hu.ne' (pow_pos hq _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_sub (by omega : j ≤ m), spinSlope, Real.log_div hq.ne' hp.ne']
  ring

theorem source_tilt_identity (hj : 2*j ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e) :
    a*spinEnergy p m j + b*spinEnergy q m j + e*((m-2*j:ℕ):ℝ) =
      (m:ℝ)*sourceLine p q r a b e + (a+b)*spinEnergy r m j := by
  rw [source_energy_linear hj hp hp', source_energy_linear hj hq hq',
    source_energy_linear hj hr hr', sourceLine, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination (j:ℝ) * (hx + hy - hz)

theorem source_tilt_lower (hm : 0 < m) (hj : 2*j ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e) :
    (m:ℝ)*sourceLine p q r a b e - (a+b)*log (√m) ≤
      a*spinEnergy p m j + b*spinEnergy q m j + e*((m-2*j:ℕ):ℝ) := by
  rw [source_tilt_identity hj hp hp' hq hq' hr hr' hx hy hz, sub_eq_add_neg, ← mul_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (source_energy_floor hm hj hr hr')
    (add_pos ha hb).le)

theorem source_tilt_formula (ha : 0 < a) (hb : 0 < b) (hh : 0 < ℓ+1-2*e) :
    let r := 1/(1+exp ((ℓ+1-2*e)/(a+b)))
    0 < r ∧ r < 1/2 ∧ (a+b)*spinSlope r = ℓ+1-2*e := by
  let x := (ℓ+1-2*e)/(a+b)
  have hx : 1 < exp x := Real.one_lt_exp_iff.mpr (div_pos hh (add_pos ha hb))
  have he : 0 < 1+exp x := by positivity
  change 0 < 1/(1+exp x) ∧ 1/(1+exp x) < 1/2 ∧ (a+b)*spinSlope (1/(1+exp x)) = _
  refine ⟨by positivity, (div_lt_iff₀ he).mpr (by linarith), ?_⟩
  have hu : (1-1/(1+exp x))/(1/(1+exp x)) = exp x := by field_simp; ring
  rw [spinSlope, hu, Real.log_exp]
  exact mul_div_cancel₀ _ (add_pos ha hb).ne'

theorem source_tilt_exists (ha : 0 < a) (hb : 0 < b) (hh : 0 < ℓ+1-2*e) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ (a+b)*spinSlope r = ℓ+1-2*e :=
  ⟨_,source_tilt_formula ha hb hh⟩

theorem source_tilt_iff (ha : 0 < a) (hb : 0 < b) :
    (∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ (a+b)*spinSlope r = ℓ+1-2*e) ↔ 0 < ℓ+1-2*e := by
  refine ⟨?_, source_tilt_exists ha hb⟩
  rintro ⟨r,hr,hr',he⟩
  rw [← he]
  exact mul_pos (add_pos ha hb) (spin_slope_pos hr hr')

end QuantumCommon
