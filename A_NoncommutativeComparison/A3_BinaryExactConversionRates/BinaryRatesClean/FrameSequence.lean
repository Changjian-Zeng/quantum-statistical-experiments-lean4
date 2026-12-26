import FrameAssemble
import FrameTail

noncomputable section
namespace NearForms
open JointGrid CongruentForms RayForms Filter
set_option maxHeartbeats 1300000

theorem sequence_of_frames {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    (h : Ordinary c g) (X : Packet L) [Nonempty X.D] {b : ℝ} (hb : 0 < b)
    (m : ℕ) (hm : 0 < m) (p : ∀ n : ℕ, 0 < n → GoodFrame c g X (m*n) b) :
    NearSequence c g := by
  obtain ⟨C, bounds⟩ := frame_bounds X
  obtain ⟨k, tail⟩ := eventually_atTop.1 (frame_tail X.D hb)
  let a := fun n : ℕ => n + k + 1
  let N := fun n => m * a n
  have large (n : ℕ) : a n ≤ N n := Nat.le_mul_of_pos_left _ hm
  have grow : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop u] with n hn
    exact le_trans (by unfold a; omega : u ≤ a n) (large n)
  refine ⟨fun n => (N n : ℝ), b, b, C, hb, hb, tendsto_natCast_atTop_atTop.comp grow,
    fun n => ?_⟩
  have an : 0 < a n := Nat.succ_pos _
  have nn : 0 < N n := an.trans_le (large n)
  have big : k ≤ N n := le_trans (by unfold a; omega : k ≤ a n) (large n)
  obtain ⟨l, u, hl, hu, lo, hi, r⟩ := bounds (N n) nn
  exact ⟨Nat.cast_pos.mpr nn,
    assemble_frame h X (p (a n) an) (tail (N n) big) hl hu lo hi r⟩

end NearForms
#print axioms NearForms.sequence_of_frames
