import QuantumCommon.FcPowFiniteProfile

/-! Finite-block lower bounds, with no logarithm of a zero common mass. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

variable {t s : ℝ} {n m : ℕ}

def fcWeight (J : Finset (Fin 2)) (s : ℝ) : ℝ :=
  (if 0 ∈ J then 0 else 1-s) + (if 1 ∈ J then 0 else s)

/-- The exponent only charges the unanchored coordinates. -/
theorem fcAt_profile_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : FcAt (fcBlock X n) (fcBlock Y m) J t)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    exp (-(fcWeight J s*t)) * commonProfile (X 0) (X 1) s ^ n ≤
      commonProfile (Y 0) (Y 1) s ^ m := by
  let d (i : Fin 2) := if i ∈ J then 0 else t
  have hp : fcMass J t = fun i => exp (-d i) := by
    funext i
    by_cases hi : i ∈ J <;> simp [fcMass,d,hi]
  have he : fcWeight J s*t = (1-s)*d 0 + s*d 1 := by
    by_cases h₀ : (0:Fin 2) ∈ J <;> by_cases h₁ : (1:Fin 2) ∈ J <;>
      simp [fcWeight,d,h₀,h₁]
    ring
  rw [he]
  exact fcFits_block_profile hx hy (hp ▸ h.2) hs

theorem fcAt_root_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : FcAt (fcBlock X n) (fcBlock Y m) J t) :
    exp (-t) * commonRoot (X 0) (X 1) ^ n ≤ commonRoot (Y 0) (Y 1) ^ m := by
  have hg : FcFits (fcBlock X n) (fcBlock Y m) (fun _ => exp (-t)) := by
    refine fcFits_mono (fcBlock_state hx n) h.2 fun i => ?_
    unfold fcMass
    split
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr h.1)
    · exact le_rfl
  have hu := fcFits_tilt_root (fcTpow_state hx n) (fcTpow_state hy m)
    (d := fun _ => t) (fcFits_recursive hg) (u := 0) (v := 0) rfl
  simpa [tiltRow,root_tpow (hx 0).1 (hx 1).1,root_tpow (hy 0).1 (hy 1).1] using hu

theorem fcLog_bound {a b t : ℝ} (ha : 0 < a^n)
    (h : exp (-t) * a^n ≤ b^m) :
    n*log a - m*log b ≤ t := by
  have hl := log_le_log (mul_pos (exp_pos _) ha) h
  rw [log_mul (exp_pos _).ne' ha.ne',log_exp,log_pow,log_pow] at hl
  linarith

theorem fcCost_root_lower (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hf : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t) :
    n*log (commonRoot (X 0) (X 1)) - m*log (commonRoot (Y 0) (Y 1)) ≤
      fcCost (fcBlock X n) (fcBlock Y m) J :=
  fcLog_bound (pow_pos ((psd_root_positive (hx 0).1 (hx 1).1).mpr hs) n)
    (fcAt_root_bound hx hy (fcLeast hf).1)

theorem fcCost_profile_lower (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (hf : ∃ t, FcAt (fcBlock X n) (fcBlock Y m) J t)
    (hu : s ∈ Set.Icc (0:ℝ) 1) :
    n*log (commonProfile (X 0) (X 1) s) - m*log (commonProfile (Y 0) (Y 1) s) ≤
      fcWeight J s * fcCost (fcBlock X n) (fcBlock Y m) J := by
  have hp : 0 < commonProfile (X 0) (X 1) s :=
    ((psd_root_positive (hx 0).1 (hx 1).1).mpr hs).trans_le
      ((profile_min (hx 0).1 (hx 1).1).2 ⟨s,hu,rfl⟩)
  exact fcLog_bound (pow_pos hp n) (fcAt_profile_bound hx hy (fcLeast hf).1 hu)

end QuantumCommon
