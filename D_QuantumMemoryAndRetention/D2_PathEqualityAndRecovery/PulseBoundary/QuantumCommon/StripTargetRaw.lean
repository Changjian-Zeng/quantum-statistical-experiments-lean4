import QuantumCommon.StripTargetProfile

noncomputable section
namespace QuantumCommon
open Real

private theorem strip_raw_cell {x y a b g : ℝ} {h : ℕ}
    (hx : 0 < x) (ha₀ : 0 ≤ a) (ha : a ≤ h)
    (hg : targetGapReal x y h a b g) (hi : ⌊a⌋₊ ≠ 0) :
    0 < h ∧ (⌊a⌋₊:ℝ)/h ∈ Set.Icc (1/(h:ℝ)) (1-1/(h:ℝ)) := by
  have hf : 1 ≤ ⌊a⌋₊ := Nat.pos_of_ne_zero hi
  have ht : (1:ℝ) ≤ a := (show (1:ℝ) ≤ ⌊a⌋₊ by exact_mod_cast hf).trans (Nat.floor_le ha₀)
  have hlt : a < h := by
    apply ha.lt_of_ne
    rintro he
    have hp := hg.1
    rw [← he, sub_self,sqrt_zero,mul_zero] at hp
    have hh : 0 < a := zero_lt_one.trans_le ht
    exact hp.not_gt (by positivity)
  have hm := (Nat.floor_le (zero_le_one.trans ht)).trans_lt hlt
  have ht' : 0 < (h:ℝ) := lt_trans (zero_lt_one.trans_le ht) hlt
  have hi' : ⌊a⌋₊ + 1 ≤ h := by exact_mod_cast hm
  refine ⟨by exact_mod_cast ht', (div_le_div_iff_of_pos_right ht').mpr (by exact_mod_cast hf),?_⟩
  rw [le_sub_iff_add_le,← add_div,div_le_one ht']
  exact_mod_cast hi'

theorem strip_target_raw :
    ∃ K : ℝ, 0 < K ∧ ∀ {p q x y t v ℓ e μ g : ℝ} {m : ℕ},
    0 < x → 0 < y → x^2+y^2=1 → 0 < ℓ → 0 < μ → 0 < g → bandGate x y ℓ e μ →
    bandMargin m p q x y t v g → ∀ j,
    bandTipValue m p q x y t v g j ≤
      (1+1/(2*g))*(1+K*√m/g)*exp ((μ*ℓ)*targetReach p m j t + μ*targetReach q m j v -
        μ*e*(m-2*j.val:ℕ)) := by
  obtain ⟨K,hK,hu⟩ := strip_target_outer_constant
  refine ⟨K,hK,?_⟩
  intro p q x y t v ℓ e μ g m hx hy hx' hℓ hμ hg hg' hm j
  have hbd := le_refl (exp ((μ*ℓ)*targetReach p m j t + μ*targetReach q m j v -
        μ*e*(m-2*j.val:ℕ)))
  by_cases hj : ⌊targetReach p m j t⌋₊ = 0 ∨ ⌊targetReach q m j v⌋₊ = 0
  · dsimp only [bandTipValue]
    split
    · next h =>
      obtain ⟨hi,hk,_⟩ := hm j h.1 h.2
      have hi' : ⌊targetReach p m j t⌋₊ ≤ m-2*j.val := by exact_mod_cast (Nat.floor_le h.1).trans hi
      have hk' : ⌊targetReach q m j v⌋₊ ≤ m-2*j.val := by exact_mod_cast (Nat.floor_le h.2).trans hk
      rw [strip_target_axis hx hy hi' hk' hj]
      refine mul_le_mul (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))) ?_ (abs_nonneg _) (by positivity)
      exact le_trans (band_filter_entry _ hμ.le hℓ.le h.1 h.2 hg') (le_of_eq (by congr 1; ring))
    · positivity
  dsimp only [bandTipValue]
  split
  · next h =>
    push Not at hj
    obtain ⟨hi,hk,h₁,h₂⟩ := hm j h.1 h.2
    obtain ⟨hh,hi'⟩ := strip_raw_cell hx h.1 hi h₁ hj.1
    obtain ⟨_,hk'⟩ := strip_raw_cell hx h.2 hk h₂ hj.2
    have hη : 0 < 1/((m-2*j.val:ℕ):ℝ) := by positivity
    obtain ⟨hr,hg₀,_⟩ := strip_target_floor hx hy hη hh h.1 h.2 hg h₁ hi' hk'
    have hup := hu hx hy hx' hh hg hr hg₀
    have hs := phase_support hx hy hx' hη hr (mul_pos hμ hℓ).le
      (fun z _ => strip_gate_support hg' z)
    have hhi := mul_le_mul_of_nonneg_left (Nat.floor_le h.1) (mul_pos hμ hℓ).le
    have hhk := mul_le_mul_of_nonneg_left (Nat.floor_le h.2) hμ.le
    let d := m-2*j.val
    have hd : 0 < (d:ℝ) := by exact_mod_cast hh
    have hs' := mul_le_mul_of_nonneg_left hs hd.le
    have hf : ∀ i : ℕ, ∀ z : ℝ, (d:ℝ) * (z*((i:ℝ)/d)) = z*i := by
      intro i z
      rw [mul_left_comm,mul_div_cancel₀ _ hd.ne']
    rw [mul_sub,mul_sub,hf,hf] at hs'
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hup (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (le_trans (Real.exp_le_exp.mpr ?_) hbd)
        (exp_pos _).le (by positivity)) (by positivity))
    · exact le_add_of_nonneg_of_le zero_le_one (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))) hK.le) hg.le)
    · unfold d at hs'
      linarith only [hhi,hhk,hs']
  · positivity

end QuantumCommon
