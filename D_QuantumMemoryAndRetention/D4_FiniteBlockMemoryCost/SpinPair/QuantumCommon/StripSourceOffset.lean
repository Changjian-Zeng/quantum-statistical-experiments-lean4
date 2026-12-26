import QuantumCommon.StripSourceRegular
import QuantumCommon.StripSourceWindow

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s V δ C d t f w : ℝ} {n : ℕ}

theorem strip_source_identity (k : Fin (n/2+1)) (hn : 0 < n) :
    stripSourceCost n p q c s w t f k =
      n*stripCost p q c s (k.val/n) (arcAdjusted p t n k.val) (arcAdjusted q f n k.val) := by
  have hk : 2*k.val ≤ n := by omega
  unfold stripSourceCost stripCost
  rw [arc_adjusted _ _ hn hk,arc_adjusted _ _ hn hk,← mul_assoc]
  dsimp only
  rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

private theorem strip_source_point (k : Fin (n/2+1))
    (hp : 0 < p) (hp' : p < 1/2) (hn : 0 < n) (hδ : 0 < δ)
    (hl : δ ≤ (k.val:ℝ)/n) (hr : (k.val:ℝ)/n ≤ 1/2-δ)
    (ho : 4*sourceOffset δ ≤ n*(1/w^2))
    (ht : (n:ℝ)*(1/w^2) ≤ n*V-t) (ht' : (n:ℝ)*V-t ≤ 2*(n*(1/w^2))) :
    stripZone V w (t/n) ∧ stripZone V w (arcAdjusted p t n k.val) ∧
      (n:ℝ)*|arcAdjusted p t n k.val-t/n| ≤ sourceOffset δ := by
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨?_,arc_adjusted_tube k hp hp' hn hδ hl hr ho ht ht',?_⟩
  · unfold stripZone
    rw [le_sub_comm,div_le_iff₀ hn',sub_le_comm,le_div_iff₀ hn']
    constructor <;> linarith only [ht,ht',show 0 ≤ (n:ℝ)*(1/w^2) by positivity]
  · rw [arcAdjusted,← sub_div,sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,
      abs_of_pos hn',mul_div_cancel₀ _ hn'.ne']
    exact source_energy_offset k hp hp' hn hδ hl hr

set_option maxHeartbeats 900000 in
theorem strip_source_offset (k : Fin (n/2+1))
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hn : 0 < n) (hw : 0 < w) (hδ : 0 < δ)
    (hl : δ ≤ (k.val:ℝ)/n) (hr : (k.val:ℝ)/n ≤ 1/2-δ)
    (ho : 4*sourceOffset δ ≤ n*(1/w^2))
    (ht : (n:ℝ)*(1/w^2) ≤ n*V-t) (ht' : (n:ℝ)*V-t ≤ 2*(n*(1/w^2)))
    (hf : (n:ℝ)*(1/w^2) ≤ n*V-f) (hf' : (n:ℝ)*V-f ≤ 2*(n*(1/w^2)))
    (hC : 0 < C) (hd : 0 < d) (h : stripResponse V C d w (stripCost p q c s (k.val/n))) :
    |stripSourceCost n p q c s w t f k - n*stripCost p q c s (k.val/n) (t/n) (f/n)| ≤
      2*C*sourceOffset δ/w := by
  obtain ⟨h₁,h₂,h₃⟩ := strip_source_point k hp hp' hn hδ hl hr ho ht ht'
  obtain ⟨h₄,h₅,h₆⟩ := strip_source_point k hq hq' hn hδ hl hr ho hf hf'
  rw [strip_source_identity k hn,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (strip_response_abs hC hd hw h h₂ h₅ h₁ h₄)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,mul_add (n:ℝ)]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₆) (div_pos hC hw).le).trans_eq (by ring)

end QuantumCommon
