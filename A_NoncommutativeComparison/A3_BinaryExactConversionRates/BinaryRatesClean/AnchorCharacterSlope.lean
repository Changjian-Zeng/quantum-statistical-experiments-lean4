import AnchorCharacterLine

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y z : A} {t r : ℝ}

theorem shift_up (s : ScalarShift ν K e u) {ρ : A →ₐ[ℝ] ℝ} (p : 0 < ρ e.val) :
    0 < Real.log (ρ (u 1)) := by
  rw [s.unit,map_sub,map_one,sub_pos] at p
  exact Real.log_pos p

theorem shift_down (s : ScalarShift ν K e u) {ρ : A →ₐ[ℝ] ℝ} (p : ρ e.val < 0) :
    Real.log (ρ (u 1)) < 0 := by
  rw [s.unit,map_sub,map_one,sub_neg] at p
  exact Real.log_neg (character_pos ρ u s.zero s.add 1) p

theorem shift_mul_log (s : ScalarShift ν K e u) (ρ : A →ₐ[ℝ] ℝ)
    (h : (∀ v ∈ K, 0 ≤ ρ v.val) ∨ (∀ v ∈ K, ρ v.val ≤ 0))
    (hy : Brackets ν K u y) (t : ℝ) (n : ℕ) :
    Real.log (ρ (u t) * ρ y ^ n) =
      Real.log (ρ (u 1)) * t + n * Real.log (ρ y) := by
  rw [Real.log_mul (character_pos ρ u s.zero s.add _).ne'
    (pow_pos (bracket_pos s hy ρ h) n).ne',shift_log s ρ h,Real.log_pow]

theorem signals_slope (s : ScalarShift ν K e u)
    (hx : Brackets ν K u x) (hy : Brackets ν K u y) (ny : ν y = 1)
    (hw : w.val = u t * y - x) (p : Signals ν S K e w) :
    ∃ r ∈ anchorSlopes ν S K e u x y, t ≤ r := by
  rcases p with ⟨ρ,hp,q,h,b⟩|⟨ρ,hp,q,h,b⟩|⟨D,p,hd,h,b⟩
  · refine ⟨_,Or.inl ⟨ρ,hp,Or.inl ⟨q,h⟩,rfl⟩,?_⟩
    rw [hw,map_sub,map_mul,sub_nonpos] at b
    have l := Real.log_le_log (mul_pos (character_pos ρ u s.zero s.add t)
      (bracket_pos s hy ρ (Or.inl h))) b
    rw [Real.log_mul (character_pos ρ u s.zero s.add _).ne'
      (bracket_pos s hy ρ (Or.inl h)).ne',shift_log s ρ (Or.inl h)] at l
    exact (le_div_iff₀ (shift_up s q)).mpr (by linarith)
  · refine ⟨_,Or.inl ⟨ρ,hp,Or.inr ⟨q,h⟩,rfl⟩,?_⟩
    rw [hw,map_sub,map_mul,sub_nonneg] at b
    have l := Real.log_le_log (bracket_pos s hx ρ (Or.inr h)) b
    rw [Real.log_mul (character_pos ρ u s.zero s.add _).ne'
      (bracket_pos s hy ρ (Or.inr h)).ne',shift_log s ρ (Or.inr h)] at l
    exact (le_div_iff_of_neg (shift_down s q)).mpr (by linarith)
  · refine ⟨_,Or.inr ⟨D,p,hd,h,rfl⟩,?_⟩
    rw [hw,map_sub,hd,s.anchor,ny,shift_derivative s D p hd h] at b
    linarith

end AnchorRates
#print axioms AnchorRates.shift_up
#print axioms AnchorRates.shift_down
#print axioms AnchorRates.shift_mul_log
#print axioms AnchorRates.signals_slope