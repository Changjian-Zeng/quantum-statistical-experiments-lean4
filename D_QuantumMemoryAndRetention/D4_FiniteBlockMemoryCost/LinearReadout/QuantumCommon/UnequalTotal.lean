import QuantumCommon.PairTotal
import QuantumCommon.UnequalBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [DecidableEq F]
theorem unequal_total (a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s v : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (ha : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hb : ∑ j, vecProj (b j) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hr : ∀ i, ∑ j, (if W i j then s i j else 0) ≤ 1/8)
    (hc : ∀ j, ∑ i, (if W i j then v i j else 0) ≤ 1/8)
    (hs : ∀ i j, W i j → 0 < s i j) (hv : ∀ i j, W i j → 0 < v i j)
    (hn : ∀ i j, W i j → 4*‖D i j‖^2 ≤ s i j*v i j) :
    (1 - ∑ i, ∑ j, if W i j then unequalEffect (a i) (b j) (s i j) (v i j) (D i j) else 0).PosSemidef := by
  let t := fun i j => if W i j then s i j else 0
  let z := fun i j => if W i j then v i j else 0
  have h1 := pair_frame_cap a t ha hr
  have h2 := pair_frame_cap b (fun j i => z i j) hb hc
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [sub_nonneg]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Finset.sum_comm (f := fun j i => ((3/2*z i j:ℝ):ℂ) • vecProj (b j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hw : W i j
    · simpa only [t,z,ite_eq_left hw] using unequal_upper (a i) (b j) (hs i j hw) (hv i j hw) (hn i j hw)
    · simp [t,z,hw]
  · rw [← add_smul,← sub_nonneg]
    have hh : (1:Matrix F F ℂ) - (((3/8:ℝ):ℂ)+((3/8:ℝ):ℂ)) • (1:Matrix F F ℂ) =
        (1-(((3/8:ℝ):ℂ)+((3/8:ℝ):ℂ))) • (1:Matrix F F ℂ) := by rw [sub_smul, one_smul]
    rw [hh]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.one.smul
    exact_mod_cast (show (0:ℝ) ≤ 1-(3/8+3/8) by norm_num)

end QuantumCommon
