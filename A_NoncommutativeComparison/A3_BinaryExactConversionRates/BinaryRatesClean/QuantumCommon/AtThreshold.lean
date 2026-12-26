import QuantumCommon.AtRead
import QuantumCommon.AtAngleLog
noncomputable section
namespace QuantumCommon
open Real Finset
set_option maxHeartbeats 1400000

open Filter

theorem atThreshold {γ D : ℝ} (hγ : 0 < γ) (hd : 0 ≤ D) (α β d f : ℕ) :
    ∃ L p : ℕ, 0 < L ∧ 0 < p ∧ ∀ K B : ℕ, 0 < K → 0 < B →
      K ≤ ((p*L^2*α+1)^(d^2))^3 → B ≤ ((p*β+1)^(f^2))^3 →
      2*log B/p + D/L + 2*log K/((p:ℝ)*↑(L^2:ℕ)) ≤ γ := by
  have he : 0 < γ/3 := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (D/(γ/3))
  have hp : (0:ℝ) < L := (div_nonneg hd he.le).trans_lt hL
  have hl : 0 < L := by exact_mod_cast hp
  have h1 : D/L ≤ γ/3 := by
    rw [div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ he).mp hL).le
  obtain ⟨p,⟨hp',hx⟩,hy⟩ := ((eventually_gt_atTop 0).and
    (atAngle_log_word α d L hl he) |>.and (atAngle_log β f he)).exists
  refine ⟨L,p,hl,hp',fun K B hK hB hk hb => ?_⟩
  rw [Nat.mul_comm _ α] at hk
  rw [Nat.mul_comm _ β] at hb
  have h2 := hx K hK hk
  rw [Nat.cast_mul] at h2
  linarith only [h1,h2,hy B hB hb]

end QuantumCommon
