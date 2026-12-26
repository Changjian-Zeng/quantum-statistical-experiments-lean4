import AnchorCharacterSlope

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y z : A} {t r : ℝ}

theorem limit_slope (s : ScalarShift ν K e u)
    (hx : Brackets ν K u x) (hy : Brackets ν K u y) (ny : ν y = 1)
    (W : ℝ → ν.toLinearMap.ker) (hw : ∀ a, (W a).val = u a * y - x)
    (ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ) (he : ℓ e = 1)
    (h : ∀ (a : A) (v : ν.toLinearMap.ker), ℓ (act ν a v) = ℓ (act ν a e) * ℓ v)
    (hp : ∀ a ∈ S, 0 ≤ ℓ (act ν a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v)
    (cut : ∀ a, a < t → ℓ (W a) ≤ 0) : ∃ r ∈ anchorSlopes ν S K e u x y, t ≤ r := by
  have close (r : ℝ) (f : ∀ a, a < t → a ≤ r) : t ≤ r := by
    by_contra! l
    obtain ⟨a,p,q⟩ := exists_between l
    exact p.not_ge (f a q)
  rcases character_cases ν e ℓ he h hp hk with ⟨ρ,p,q,g,b⟩|⟨ρ,p,q,g,b⟩|⟨D,p,hd,g,b⟩
  · refine ⟨_,Or.inl ⟨ρ,p,Or.inl ⟨q,g⟩,rfl⟩,close _ ?_⟩
    intro a ha
    have v := b (W a) (cut a ha)
    rw [hw,map_sub,map_mul,sub_nonpos] at v
    have l := Real.log_le_log (mul_pos (character_pos ρ u s.zero s.add a)
      (bracket_pos s hy ρ (Or.inl g))) v
    rw [Real.log_mul (character_pos ρ u s.zero s.add _).ne'
      (bracket_pos s hy ρ (Or.inl g)).ne',shift_log s ρ (Or.inl g)] at l
    exact (le_div_iff₀ (shift_up s q)).mpr (by linarith)
  · refine ⟨_,Or.inl ⟨ρ,p,Or.inr ⟨q,g⟩,rfl⟩,close _ ?_⟩
    intro a ha
    have v := b (W a) (cut a ha)
    rw [hw,map_sub,map_mul,sub_nonneg] at v
    have l := Real.log_le_log (bracket_pos s hx ρ (Or.inr g)) v
    rw [Real.log_mul (character_pos ρ u s.zero s.add _).ne'
      (bracket_pos s hy ρ (Or.inr g)).ne',shift_log s ρ (Or.inr g)] at l
    exact (le_div_iff_of_neg (shift_down s q)).mpr (by linarith)
  · refine ⟨_,Or.inr ⟨D,p,hd,g,rfl⟩,close _ ?_⟩
    intro a ha
    have v := b (W a) (cut a ha)
    rw [hw,map_sub,hd,s.anchor,ny,shift_derivative s D p hd g] at v
    linarith

theorem slopes_nonempty (ν : A →ₐ[ℝ] ℝ) (e : ν.toLinearMap.ker)
    (ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ) (he : ℓ e = 1)
    (h : ∀ (a : A) (v : ν.toLinearMap.ker), ℓ (act ν a v) = ℓ (act ν a e) * ℓ v)
    {S : Set A} {K : Set ν.toLinearMap.ker}
    (hp : ∀ a ∈ S, 0 ≤ ℓ (act ν a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v)
    (u : ℝ → A) (x y : A) : (anchorSlopes ν S K e u x y).Nonempty := by
  rcases character_cases ν e ℓ he h hp hk with ⟨ρ,p,q,g,_⟩|⟨ρ,p,q,g,_⟩|⟨D,p,hd,g,_⟩
  · exact ⟨_,Or.inl ⟨ρ,p,Or.inl ⟨q,g⟩,rfl⟩⟩
  · exact ⟨_,Or.inl ⟨ρ,p,Or.inr ⟨q,g⟩,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨D,p,hd,g,rfl⟩⟩

end AnchorRates
#print axioms AnchorRates.limit_slope
#print axioms AnchorRates.slopes_nonempty