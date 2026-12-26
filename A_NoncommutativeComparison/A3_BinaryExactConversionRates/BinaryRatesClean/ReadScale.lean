import PacketRead
import LiftLaws
import PacketBounds

noncomputable section
namespace JointGrid
open scoped NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

theorem read_zero (hw : OpenPowers w) (r : Reading w f) : f (Packet.zero L) = 0 := by
  have e := r.equal (packet_add_zero hw (Packet.zero L))
  rw [r.add] at e
  linarith

theorem read_nonneg (hw : OpenPowers w) (r : Reading w f) (X : Packet L) : 0 ≤ f X := by
  rw [← read_zero hw r]
  let _ : IsEmpty (Packet.zero L).D := inferInstanceAs (IsEmpty Empty)
  exact r.mono (empty_across w (Packet.zero L).val X.val)

theorem read_scalar (hw : OpenPowers w) (r : Reading w f) (c : ℝ≥0) :
    f (scalarPacket w c) = (c:ℝ) := by
  let g : ℝ≥0 →+* ℝ := {
    toFun := fun t => f (scalarPacket w t)
    map_zero' := by rw [scalar_packet_zero,read_zero hw r]
    map_one' := by rw [scalar_packet_one,r.one]
    map_add' := fun a b => (r.equal (scalar_packet_add hw (flag_law hw) a b)).trans (r.add _ _)
    map_mul' := fun a b => (r.equal (scalar_packet_mul hw a b)).trans (r.mul _ _) }
  have mono : Monotone g := by
    intro a b ab
    obtain ⟨d,rfl⟩ := exists_add_of_le ab
    rw [map_add]
    exact le_add_of_nonneg_right (read_nonneg hw r _)
  have near (n : ℕ) : |(n:ℝ) * (g c - (c:ℝ))| ≤ 1 := by
    let m := ⌊(n:ℝ≥0) * c⌋₊
    have lo : (m:ℝ≥0) ≤ n * c := Nat.floor_le (by positivity)
    have hi : (n:ℝ≥0) * c < m + 1 := Nat.lt_floor_add_one _
    have low := mono lo
    have high := mono hi.le
    rw [map_natCast,map_mul,map_natCast] at low
    rw [map_mul,map_natCast,map_add,map_natCast,map_one] at high
    have l : (m:ℝ) ≤ (n:ℝ) * c := by exact_mod_cast lo
    have u : (n:ℝ) * c < m + 1 := by exact_mod_cast hi
    rw [abs_le]
    constructor
    · linarith
    · linarith
  change g c = (c:ℝ)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |g c - (c:ℝ)|)
  have le := near n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at le
  exact le.not_gt ((div_lt_iff₀ pos).mp hn)

theorem read_scale (hw : OpenPowers w) (r : Reading w f) {c : ℝ≥0} (hc : 0 < c)
    (X : Packet L) : f (Packet.scale w c X) = (c:ℝ) * f X := by
  rw [← r.equal (scalar_packet_act hw hc X),r.mul,read_scalar hw r]

theorem read_pos [Finite L] (hw : OpenPowers w) (r : Reading w f) (X : Packet L) [Nonempty X.D] :
    0 < f X := by
  obtain ⟨t,ht,h⟩ := packet_lower hw X
  have le : f (Packet.one L) ≤ f (Packet.scale w t X) := r.mono h
  rw [r.one,read_scale hw r ht] at le
  by_contra! hx
  exact zero_lt_one.not_ge (le.trans (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_pos.mpr ht).le hx))

end JointGrid
#print axioms JointGrid.read_zero
#print axioms JointGrid.read_nonneg
#print axioms JointGrid.read_scalar
#print axioms JointGrid.read_scale
#print axioms JointGrid.read_pos
