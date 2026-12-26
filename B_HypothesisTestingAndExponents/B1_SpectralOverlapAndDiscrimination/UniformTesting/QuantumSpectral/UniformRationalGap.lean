import QuantumSpectral.UniformSeparation
import QuantumSpectral.UniformRational
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}
variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
include kx ky hx hy


/-- A strict gap always has a certificate with three rational parameters.
The pair bound is uniform in both labels, even when the maximizing pair
varies with n. No commutativity, common support or faithfulness is required. -/
theorem rational_gap_iff :
    (¬ ∀ o r, compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ↔
    ∃ q a b : ℚ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧
      (∀ᶠ n : ℕ in atTop, ∀ i j, blockLoss {X i} {Y j} q 0 n ≤ (a:ℝ)^n) ∧
      ∃ᶠ n : ℕ in atTop, (b:ℝ)^n ≤ blockLoss (range X) (range Y) q 0 n := by
  have sx := range_nonempty X
  have sy := range_nonempty Y
  have ax := forall_mem_range.mpr hx
  have ay := forall_mem_range.mpr hy
  constructor
  · intro h
    obtain ⟨d,r,a,b,pa,ab,up,big⟩ := (strict_gap_iff kx ky hx hy).mp h
    have pb := pa.trans ab
    have small : Real.log (Real.exp (-r)*a/b) + d < d-r := by
      have e : Real.log (Real.exp (-r)*a/b) < -r := by
        rw [Real.log_lt_iff_lt_exp (by positivity),div_lt_iff₀ pb]
        exact mul_lt_mul_of_pos_left ab (Real.exp_pos _)
      linarith
    obtain ⟨q,hq,qh⟩ := exists_rat_btwn small
    have gap : Real.exp (-r)*a < Real.exp ((q:ℝ)-d)*b := by
      rw [← div_lt_iff₀ pb,← Real.log_lt_iff_lt_exp (by positivity)]
      linarith
    obtain ⟨c,lc,ch⟩ := exists_rat_btwn gap
    obtain ⟨e,ce,eh⟩ := exists_rat_btwn ch
    have pos := mul_pos (Real.exp_pos (-r)) pa
    refine ⟨q,c,e,pos.trans lc,ce,?_,?_⟩
    · filter_upwards [eventually_gt_atTop (0:ℕ),eventual_power_le pos lc 0 4] with n hn k
      intro i j
      rw [pow_zero,mul_one,mul_pow] at k
      have hd : (q:ℝ) ≤ d + -r := by linarith
      have hr : (0:ℝ) ≤ r + -r := by simp
      have xx : ∀ t ∈ ({X i} : Set (Space m)), t.PosSemidef := by simpa using hx i
      have yy : ∀ t ∈ ({Y j} : Set (Space m)), t.PosSemidef := by simpa using hy j
      have m₁ := singleton_nonempty (X i)
      have m₂ := singleton_nonempty (Y j)
      have z := block_weights_mono isCompact_singleton isCompact_singleton m₁ m₂ xx yy hd hr n
      rw [shift_block_loss_psd isCompact_singleton isCompact_singleton m₁ m₂ xx yy,
        scale,Real.exp_nat_mul] at z
      apply z.trans
      apply le_trans (mul_le_mul_of_nonneg_left (up n hn i j) (by positivity))
      rw [← mul_assoc,mul_comm _ (4:ℝ),mul_assoc]
      exact k
    · refine big.mono fun n hn => ?_
      have z := block_weights_mono kx ky sx sy ax ay (show d+((q:ℝ)-d) ≤ q by linarith)
        (show r+((q:ℝ)-d) ≤ 0 by linarith) n
      rw [shift_block_loss_psd kx ky sx sy ax ay,scale,Real.exp_nat_mul] at z
      apply le_trans (pow_le_pow_left₀ ((pos.trans lc).trans ce).le eh.le n)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans z
  · rintro ⟨q,a,b,pa,ab,up,big⟩ h
    obtain ⟨i,j,v,c,f⟩ := (uniform_hardest_iff kx ky hx hy).mp h q 0
    have va : v ≤ a := by
      apply le_of_tendsto c
      filter_upwards [up,eventually_gt_atTop (0:ℕ)] with n h hn
      have nn := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
        (singleton_nonempty (X i)) (singleton_nonempty (Y j))
        (by simpa using hx i) (by simpa using hy j) q 0 n
      rw [one_div]
      exact (Real.rpow_le_rpow nn (h i j) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
        (Real.pow_rpow_inv_natCast pa.le hn.ne')
    obtain ⟨n,bn,kn,hn⟩ := (big.and_eventually
      ((f.eventually_lt_const (va.trans_lt ab)).and (eventually_gt_atTop (0:ℕ)))).exists
    rw [one_div] at kn
    exact kn.not_ge ((Real.pow_rpow_inv_natCast (pa.trans ab).le hn.ne').symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg (pa.trans ab).le n) bn (by positivity)))

end QuantumSpectral

#print axioms QuantumSpectral.rational_gap_iff
