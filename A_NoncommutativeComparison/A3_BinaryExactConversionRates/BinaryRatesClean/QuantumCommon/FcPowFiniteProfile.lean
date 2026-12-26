import QuantumCommon.FcPowFiniteTilt

/-! Weighted inequalities at the limiting root and every profile parameter. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

open Filter
variable {d : Fin 2 → ℝ} {u v s : ℝ} {n m : ℕ}

theorem fcFits_tilt_root (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcFits X Y (fun i => exp (-d i))) (he : u + d 1 = v + d 0) :
    exp (-d 0) * commonRoot (X 0) (tiltRow (X 1) u) ≤
      commonRoot (Y 0) (tiltRow (Y 1) v) := by
  have hA := tiltRow_psd (hx 1).1 u
  have hB := tiltRow_psd (hy 1).1 v
  apply le_of_tendsto_of_tendsto ((psd_root_limit (hx 0).1 hA).const_mul (exp (-d 0)))
    (psd_root_limit (hy 0).1 hB)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp := (exp_pos (-d 0)).le
  have hm := psd_mass_nn (hx 0).1 hA n
  have hl := rpow_le_rpow (mul_nonneg (pow_nonneg hp n) hm)
    (fcFits_tilt_max hx hy h he n) (by positivity : (0 : ℝ) ≤ 1/(n:ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.mul_rpow (pow_nonneg hp n) hm,← Real.rpow_natCast_mul hp,
    mul_one_div,div_self hn'.ne',Real.rpow_one] at hl
  exact hl

theorem fcFits_profile (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcFits X Y (fun i => exp (-d i))) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    exp (-((1-s)*d 0 + s*d 1)) * commonProfile (X 0) (X 1) s ≤
      commonProfile (Y 0) (Y 1) s := by
  obtain ⟨u,hu⟩ := (profile_attained (hx 0).1 (hx 1).1 hs).1
  let v := u + d 1 - d 0
  have h' := fcFits_tilt_root hx hy h (u := u) (v := v) (by unfold v; ring)
  have hv : exp (-(s*v)) * commonRoot (Y 0) (tiltRow (Y 1) v) ≤
      commonProfile (Y 0) (Y 1) s :=
    (profile_attained (hy 0).1 (hy 1).1 hs).2 ⟨v,rfl⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans hv)
  rw [← hu,← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show -((1-s)*d 0 + s*d 1) + -(s*u) = -(s*v) + -d 0 by unfold v; ring]

theorem fcFits_recursive {p : Fin 2 → ℝ} (h : FcFits (fcBlock X n) (fcBlock Y m) p) :
    FcFits (fun i => tpow (X i) n) (fun i => tpow (Y i) m) p := by
  have undo {K : Type} (M : Sq K) (k : ℕ) :
      (tensorPowerMat M k).submatrix (recursiveWord K k).symm (recursiveWord K k).symm =
        tpow M k := by
    rw [← tpow_word]
    ext i j
    simp
  simpa only [fcBlock,undo] using
    fcFits_relabel h (recursiveWord I n).symm (recursiveWord G m).symm

theorem fcFits_block_profile (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (h : FcFits (fcBlock X n) (fcBlock Y m) (fun i => exp (-d i)))
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    exp (-((1-s)*d 0 + s*d 1)) * commonProfile (X 0) (X 1) s ^ n ≤
      commonProfile (Y 0) (Y 1) s ^ m := by
  simpa only [profile_tpow (hx 0).1 (hx 1).1 n hs,profile_tpow (hy 0).1 (hy 1).1 m hs] using
    fcFits_profile (fcTpow_state hx n) (fcTpow_state hy m) (fcFits_recursive h) hs

end QuantumCommon
