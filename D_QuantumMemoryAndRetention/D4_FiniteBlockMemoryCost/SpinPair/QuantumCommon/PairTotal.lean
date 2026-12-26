import QuantumCommon.PairPositive

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem pair_row (v : F → ℂ) (s : Fin d → ℝ)
    (h : ∑ j, s j ≤ 1/8) :
    ∑ j, ((3/2*s j:ℝ):ℂ) • vecProj v ≤ ((3/16:ℝ):ℂ) • vecProj v := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum,← Finset.mul_sum,← sub_nonneg,← sub_smul,
    ← Complex.ofReal_sub]
  have hp : 0 ≤ 3/16 - 3/2 * ∑ j, s j := by linarith
  exact ((vecProj_posSemidef v).smul (by exact_mod_cast hp)).nonneg

variable [DecidableEq F]
theorem pair_frame_cap (a : Fin d → F → ℂ) (s : Fin d → Fin d → ℝ)
    (ha : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (h : ∀ i, ∑ j, s i j ≤ 1/8) :
    ∑ i, ∑ j, ((3/2*s i j:ℝ):ℂ) • vecProj (a i) ≤
      ((3/8:ℝ):ℂ) • (1 : Matrix F F ℂ) := by
  refine le_trans (Finset.sum_le_sum fun i _ => pair_row (a i) (s i) (h i)) ?_
  rw [← Finset.smul_sum]
  have ht := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)
  have hc : 0 ≤ ((3/16:ℝ):ℂ) := by exact_mod_cast (show (0:ℝ) ≤ 3/16 by norm_num)
  have hz := (ht.smul hc).nonneg
  rw [smul_sub,smul_smul,sub_nonneg] at hz
  rw [show ((3/16:ℝ):ℂ)*2 = ((3/8:ℝ):ℂ) by push_cast; ring] at hz
  exact hz

theorem pair_total (a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (ha : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hb : ∑ j, vecProj (b j) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hr : ∀ i, ∑ j, (if W i j then s i j else 0) ≤ 1/8)
    (hc : ∀ j, ∑ i, (if W i j then s i j else 0) ≤ 1/8)
    (hn : ∀ i j, W i j → 2*‖D i j‖ ≤ s i j) :
    (1 - ∑ i, ∑ j, if W i j then pairEffect (a i) (b j) (s i j) (D i j) else 0).PosSemidef := by
  let t := fun i j => if W i j then s i j else 0
  have h1 := pair_frame_cap a t ha hr
  have h2 := pair_frame_cap b (fun j i => t i j) hb hc
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [sub_nonneg]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Finset.sum_comm (f := fun j i => ((3/2*t i j:ℝ):ℂ) • vecProj (b j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hw : W i j
    · simpa only [t,ite_eq_left hw] using pair_upper (a i) (b j) (hn i j hw)
    · simp [t,hw]
  · rw [← add_smul,← sub_nonneg]
    have hh : (1:Matrix F F ℂ) - (((3/8:ℝ):ℂ)+((3/8:ℝ):ℂ)) • (1:Matrix F F ℂ) =
        (1-(((3/8:ℝ):ℂ)+((3/8:ℝ):ℂ))) • (1:Matrix F F ℂ) := by rw [sub_smul, one_smul]
    rw [hh]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.one.smul
    exact_mod_cast (show (0:ℝ) ≤ 1-(3/8+3/8) by norm_num)

end QuantumCommon
