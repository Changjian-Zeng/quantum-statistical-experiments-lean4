import QuantumCommon.StripSourceNear

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r : ℝ}

set_option maxHeartbeats 1200000 in
theorem strip_source_target
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ δ η E W P : ℝ, 0 < δ ∧ 0 < η ∧ 0 < E ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {m : ℕ} {w t f g : ℝ} (j : Fin (m/2+1)), 0 < m → W ≤ w → P < m/w^3 →
    |(j.val:ℝ)/m-r| ≤ δ → stripZone (bandLevel p q s a b r ℓ) w (t/m) →
    stripZone (bandLevel p q s a b r ℓ) w (f/m) → 0 < g → bandMargin m p q c s t f g →
    stripTargetInner m p q t f η j ∧
      m*stripCost p q c s (j.val/m) (t/m) (f/m) ≤ stripTargetCost m p q c s t f j + E := by
  obtain ⟨δ,η,W,P,hδ,hη,hW,hP,hnear⟩ := strip_source_near hp hp' hq hq' hc hs huv h
  obtain ⟨C,hC,hchange⟩ := strip_corner_change hc hs huv hη
  refine ⟨δ,η,C*(stripRound p η+stripRound q η),W,P,hδ,hη,
    mul_pos hC (add_pos (strip_round_pos hp hp') (strip_round_pos hq hq')),hW,hP,?_⟩
  intro m w t f g j hm hw hsize hz ht hf hg hmargin
  obtain ⟨hl,hr,hh,h₁,h₂,hreg,hgap⟩ := hnear j hm hw hsize hz ht hf
  have hh' : 0 < m-2*j.val := by
    exact_mod_cast (mul_pos hη (show (0:ℝ) < m by positivity)).trans_le hh
  obtain ⟨hi,hx,hdx⟩ := strip_corner_axis j hp hp' hm hh' hη hl hr hreg.1.1.1 h₁
  obtain ⟨hk,hy,hdy⟩ := strip_corner_axis j hq hq' hm hh' hη hl hr hreg.1.1.2 h₂
  obtain ⟨hreg',_,hgap'⟩ := strip_target_floor hc hs hη hh' hi hk hg
    (hmargin j hi hk).2.2.1 hx hy
  have h₃ := hchange _ _ _ _ (phase_margin hη hreg) hgap hreg' hgap'
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) (m-2*j.val))
  rw [mul_left_comm _ C, mul_add ((m-2*j.val:ℕ):ℝ)] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left (add_le_add hdx hdy) hC.le)
  have hm' : (0:ℝ) < m := by positivity
  have he : (m:ℝ)*(1-2*(j.val/m)) = ((m-2*j.val:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2*j.val ≤ m),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  refine ⟨fun _ _ => ⟨hh,hx,hy⟩,?_⟩
  rw [stripCost,← mul_assoc,he,stripTargetCost]
  rw [mul_sub] at h₅
  exact sub_le_iff_le_add'.mp h₅

end QuantumCommon
