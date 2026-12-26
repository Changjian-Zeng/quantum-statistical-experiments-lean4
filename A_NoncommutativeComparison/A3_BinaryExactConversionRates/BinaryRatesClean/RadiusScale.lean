import SymRadius
import StackWeight

noncomputable section
namespace CongruentForms
open JointGrid Real
set_option maxHeartbeats 450000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem sym_stretch_value (h : Ordinary c g) (s : L → ℝ) (hs : ∀ i, 0 < s i)
    (X : Packet L) (n : ℕ) :
    g (symPacket (stretchBy s hs X) n) =
      (weightFactor c s ^ (∑ i, c i))^n * g (symPacket X n) := by
  have e : symPacket (stretchBy s hs X) n =
      stretchBy (fun i => s i ^ n) (fun i => pow_pos (hs i) n) (symPacket X n) := by
    unfold stretchBy packetOf symPacket
    congr 1
    funext i
    exact symAct_smul (s i) (X.val i) n
  have hp := (weight_pos c hs).le
  rw [e,stretch_value h,weight_pow c hs,← rpow_natCast_mul hp,
    mul_comm (n:ℝ) (∑ i, c i),rpow_mul_natCast hp]

theorem radius_stretch (h : Ordinary c g) (s : L → ℝ) (hs : ∀ i, 0 < s i) (X : Packet L) :
    symRadius c g (stretchBy s hs X) = weightFactor c s * symRadius c g X := by
  have hp := weight_pos c hs
  have hx := sym_maximum h X
  have hy := sym_maximum h (stretchBy s hs X)
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hp]
    refine hx.2 ⟨div_nonneg hy.1.1 hp.le, fun n hn => ?_⟩
    rw [div_rpow hy.1.1 hp.le,div_pow,div_le_iff₀ (pow_pos (rpow_pos_of_pos hp _) _),mul_comm]
    exact (hy.1.2 n hn).trans_eq (sym_stretch_value h s hs X n)
  · refine hy.2 ⟨mul_nonneg hp.le hx.1.1, fun n hn => ?_⟩
    rw [mul_rpow hp.le hx.1.1,mul_pow,sym_stretch_value h s hs X n]
    exact mul_le_mul_of_nonneg_left (hx.1.2 n hn) (pow_nonneg (rpow_nonneg hp.le _) _)

theorem radius_scale (h : Ordinary c g) {a : ℝ} (ha : 0 < a) (X : Packet L) :
    symRadius c g (stretchBy (fun _ => a) (fun _ => ha) X) = a * symRadius c g X := by
  rw [radius_stretch h,weight_const h.degree ha]

end CongruentForms
#print axioms CongruentForms.sym_stretch_value
#print axioms CongruentForms.radius_stretch
#print axioms CongruentForms.radius_scale
