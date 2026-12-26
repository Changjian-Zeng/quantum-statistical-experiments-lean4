import QuantumCommon.RootProfile
import QuantumCommon.ScaledOrder

namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B : Sq I} {C D : Sq J} {n m : ℕ}

theorem profile_scaled_min (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) :
    IsLeast ((fun s => exp (s*t) * commonProfile A B s) '' Set.Icc 0 1)
      (commonRoot A (tiltRow B t)) := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  have h := scale_profile_le hv h₁ h₂ ea eb t
  have eq : ((fun s => exp (s*t) * commonProfile A B s) '' Set.Icc 0 1) =
      ((fun s => exp (s*t) * pressure (sharedWeight (colMass V) a b)
        (sharedRatio a b) s) '' Set.Icc 0 1) := by
    apply Set.image_congr
    intro s hs
    rw [profile_eq hv h₁ h₂ ea eb hs]
  rw [eq]
  exact h

private theorem exp_power_match {t u : ℝ} (he : n*t = m*u) (s : ℝ) :
    exp (s*t)^n = exp (s*u)^m := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_left_comm (n:ℝ), he, mul_left_comm (m:ℝ)]

/-- Comparing every matched scaling of the limiting roots is equivalent
to comparing every order. This statement makes no channel assumption. -/
theorem scale_iff_profile (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) (hm : 0 < m) :
    (∀ t u : ℝ, n*t = m*u →
      commonRoot A (tiltRow B t)^n ≤ commonRoot C (tiltRow D u)^m) ↔
    (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ^ n ≤ commonProfile C D s ^ m) := by
  constructor
  · intro h s hs
    obtain ⟨t,ht⟩ := (profile_attained ha hb hs).1
    let u := (n:ℝ)*t/m
    have he : (n:ℝ)*t = m*u := (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).symm
    have hdu : exp (-(s*u)) * commonRoot C (tiltRow D u) ≤ commonProfile C D s :=
      (profile_attained hc hd hs).2 ⟨u,rfl⟩
    rw [← ht, mul_pow, ← neg_mul, exp_power_match he, neg_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (h t u he) (pow_nonneg (exp_pos _).le m))
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (exp_pos _).le (psd_root_nn hc (tiltRow_psd hd u))) hdu m
  · intro h t u he
    obtain ⟨s,hs,hsu⟩ := (profile_scaled_min hc hd u).1
    have ht : commonRoot A (tiltRow B t) ≤ exp (s*t) * commonProfile A B s :=
      (profile_scaled_min ha hb t).2 ⟨s,hs,rfl⟩
    apply le_trans (pow_le_pow_left₀ (psd_root_nn ha (tiltRow_psd hb t)) ht n)
    rw [← hsu, mul_pow, mul_pow, exp_power_match he]
    exact mul_le_mul_of_nonneg_left (h s hs) (pow_nonneg (exp_pos _).le _)

theorem shared_profile_order (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n) (hm : 0 < m)
    (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ^ n ≤ commonProfile C D s ^ m :=
  (scale_iff_profile ha.1 hb.1 hc.1 hd.1 hm).mp
    (fun _ _ he => scaled_root_order ha hb hc hd hn hm h he)

theorem profile_bound (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n) (hm : 0 < m)
    (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < commonProfile A B s) (hq : 0 < commonProfile C D s)
    (hl : commonProfile C D s < 1) :
    (m:ℝ) ≤ log (commonProfile A B s) / log (commonProfile C D s) * n :=
  slope_from_mass hp hq hl (shared_profile_order ha hb hc hd hn hm h s hs)

end QuantumCommon
