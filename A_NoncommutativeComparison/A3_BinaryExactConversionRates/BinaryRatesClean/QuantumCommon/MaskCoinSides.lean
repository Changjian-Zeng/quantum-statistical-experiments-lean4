import QuantumCommon.MaskCoin
import QuantumCommon.SingularPairContinuousBase

namespace QuantumCommon
open QCert BlockDiagMemory

theorem bern_side_left {r : ℝ} (_h : r ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    edgeSeg 0 (1-r) s + edgeSeg (1-0) (1-(1-r)) s = edgeSeg 1 r s := by
  have hz : edgeSeg 0 (1-r) s = 0 := by simp [edgeSeg]
  rw [hz,zero_add,sub_zero,sub_sub_cancel]

theorem bern_side_right {r : ℝ} (_h : r ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    edgeSeg r 1 s + edgeSeg (1-r) (1-1) s = edgeSeg r 1 s := by
  have hz : edgeSeg (1-r) (1-1) s = 0 := by simp [edgeSeg]
  rw [hz,add_zero]

theorem bern_weighted {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (w : ℝ → ℝ) :
    bernMinimum w (u,v) =
      sInf ((fun s => w s * commonProfile (bernState u) (bernState v) s) '' Set.Icc 0 1) := by
  unfold bernMinimum
  congr 1
  apply Set.image_congr
  intro s hs
  rw [bern_profile hu hv hs]

theorem bern_root {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    bernMinimum (fun _ => 1) (u,v) = commonRoot (bernState u) (bernState v) := by
  rw [bern_weighted hu hv]
  simpa only [one_mul] using (profile_min (bern_state hu).1 (bern_state hv).1).csInf_eq

end QuantumCommon