import QuantumCommon.AltHellyChord

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real
variable {a t : ℝ}

theorem altChord_above (ha : 0 < a) (ht : 0 < t) (h : t ≤ a) :
    altChord t ≤ t * (altChord a / a) := by
  have h₁ := altChord_convex.2 (Set.mem_univ a) (Set.mem_univ 0)
    (div_pos ht ha).le (sub_nonneg.mpr ((div_le_one ha).mpr h)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ ha.ne',altChord_zero] at h₁
  exact h₁.trans_eq (by ring)

theorem altChord_below (ha : 0 < a) (ht : t < 0) :
    t * (altChord a / a) ≤ altChord t := by
  have hd : 0 < a - t := by linarith
  have h₁ := altChord_convex.2 (Set.mem_univ t) (Set.mem_univ a)
    (div_pos ha hd).le (div_pos (neg_pos.mpr ht) hd).le (by field_simp; ring)
  simp only [smul_eq_mul] at h₁
  rw [show a / (a-t) * t + -t / (a-t) * a = 0 by field_simp; ring,altChord_zero] at h₁
  field_simp at h₁ ⊢
  linarith

def altDefect := log 2 - 2 * altChord (1/2)

theorem altDefect_pos : 0 < altDefect := by
  unfold altDefect
  linarith [altChord_half]

theorem altChord_bound (hl : 1/2 ≤ a) (hu : a ≤ 1) :
    (1-a) * altDefect ≤ log 2 - altChord a / a := by
  have hh := altChord_convex.2 (Set.mem_univ (1/2)) (Set.mem_univ 1)
    (show 0 ≤ 2*(1-a) by linarith) (show 0 ≤ 2*a-1 by linarith) (by ring)
  simp only [smul_eq_mul,altChord_one] at hh
  rw [show 2*(1-a)*(1/2)+(2*a-1)*1 = a by ring] at hh
  have he := mul_nonneg (sub_nonneg.mpr hu) altDefect_pos.le
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < a)]
  have h : altChord a ≤ a*log 2 - (1-a)*altDefect := by unfold altDefect; linarith
  linarith [mul_le_of_le_one_right he hu]

end QuantumCommon
