import AnchorCharacterSlope

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y z : A} {t r : ℝ}

theorem deriv_power (D : A →ₗ[ℝ] ℝ)
    (hd : ∀ a b, D (a*b) = ν a * D b + D a * ν b) (nx : ν x = 1) (n : ℕ) :
    D (x^n) = n * D x := by
  induction n with
  | zero =>
    have f := hd 1 1
    rw [one_mul,map_one ν,one_mul,mul_one] at f
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linarith only [f]
  | succ n ih =>
    rw [pow_succ,hd,map_pow,nx,one_pow,ih,Nat.cast_succ]
    ring

theorem bracket_scaled_pos (s : ScalarShift ν K e u)
    (bz : ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (ρ : A →ₐ[ℝ] ℝ) (h : (∀ v ∈ K, 0 ≤ ρ v.val) ∨ (∀ v ∈ K, ρ v.val ≤ 0)) :
    0 < ρ z := by
  obtain ⟨c,p,b⟩ := bz
  have q := bracket_pos s b ρ h
  rw [map_smul,smul_eq_mul] at q
  exact pos_of_mul_pos_right q p.le

theorem slope_general (s : ScalarShift ν K e u) (hx : Brackets ν K u x)
    (hy : Brackets ν K u y) (nx : ν x = 1) (ny : ν y = 1)
    (nz : 0 < ν z) (pz : ∀ ρ : A →ₐ[ℝ] ℝ,
      ((∀ v ∈ K, 0 ≤ ρ v.val) ∨ (∀ v ∈ K, ρ v.val ≤ 0)) → 0 < ρ z)
    {n : ℕ} (hw : w.val = z * (u t * y^n - x^n)) (kw : w ∈ K)
    (hr : r ∈ anchorSlopes ν S K e u x y) : (n:ℝ) * r ≤ t := by
  rcases hr with ⟨ρ,_,⟨q,h⟩|⟨q,h⟩,rfl⟩|⟨D,p,hd,h,rfl⟩
  · have b := h w kw
    rw [hw,map_mul,map_sub,map_mul,map_pow,map_pow] at b
    have c := sub_nonneg.mp (nonneg_of_mul_nonneg_right b (pz ρ (Or.inl h)))
    have l := Real.log_le_log (pow_pos (bracket_pos s hx ρ (Or.inl h)) n) c
    rw [shift_mul_log s ρ (Or.inl h) hy,Real.log_pow] at l
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (shift_up s q)).mpr (by linarith)
  · have b := h w kw
    rw [hw,map_mul,map_sub,map_mul,map_pow,map_pow] at b
    have c := sub_nonpos.mp (nonpos_of_mul_nonpos_right b (pz ρ (Or.inr h)))
    have l := Real.log_le_log (mul_pos (character_pos ρ u s.zero s.add _)
      (pow_pos (bracket_pos s hy ρ (Or.inr h)) n)) c
    rw [shift_mul_log s ρ (Or.inr h) hy,Real.log_pow] at l
    rw [← mul_div_assoc]
    exact (div_le_iff_of_neg (shift_down s q)).mpr (by linarith)
  · have b := h w kw
    have zero : ν (u t * y^n - x^n) = 0 := by
      rw [map_sub,map_mul,map_pow,map_pow,s.anchor,nx,ny,one_pow,one_mul,sub_self]
    rw [hw,hd,zero,mul_zero,add_zero] at b
    have c := nonneg_of_mul_nonneg_right b nz
    rw [map_sub,hd,s.anchor,map_pow ν,ny,one_pow,shift_derivative s D p hd h,
      deriv_power D hd nx,deriv_power D hd ny] at c
    linarith

theorem slope_of_aux (s : ScalarShift ν K e u) (hx : Brackets ν K u x)
    (hy : Brackets ν K u y) (nx : ν x = 1) (ny : ν y = 1)
    (nz : 0 < ν z) (bz : ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (hw : w.val = z * (u t * y - x)) (kw : w ∈ K)
    (hr : r ∈ anchorSlopes ν S K e u x y) : r ≤ t := by
  have f := slope_general s hx hy nx ny nz (bracket_scaled_pos s bz) (n:=1)
    (w:=w) (t:=t) (by simpa only [pow_one] using hw) kw hr
  simpa only [Nat.cast_one,one_mul] using f

theorem slope_of_act (s : ScalarShift ν K e u) (hx : Brackets ν K u x)
    (hy : Brackets ν K u y) (nx : ν x = 1) (ny : ν y = 1)
    (nz : 0 < ν z) (bz : ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (hw : w.val = u t * y - x) (kw : act ν z w ∈ K)
    (hr : r ∈ anchorSlopes ν S K e u x y) : r ≤ t :=
  slope_of_aux s hx hy nx ny nz bz (w:=act ν z w) (by rw [act_val,hw]) kw hr

theorem slope_of_power (s : ScalarShift ν K e u) (hx : Brackets ν K u x)
    (hy : Brackets ν K u y) (nx : ν x = 1) (ny : ν y = 1)
    {n : ℕ} (hw : w.val = u t * y^n - x^n) (kw : w ∈ K)
    (hr : r ∈ anchorSlopes ν S K e u x y) : (n:ℝ) * r ≤ t :=
  slope_general s hx hy nx ny (z:=1) (by rw [map_one]; exact one_pos)
    (fun ρ _ => by rw [map_one]; exact one_pos) (w:=w) (by rw [one_mul,hw]) kw hr

end AnchorRates
#print axioms AnchorRates.deriv_power
#print axioms AnchorRates.bracket_scaled_pos
#print axioms AnchorRates.slope_general
#print axioms AnchorRates.slope_of_aux
#print axioms AnchorRates.slope_of_act
#print axioms AnchorRates.slope_of_power