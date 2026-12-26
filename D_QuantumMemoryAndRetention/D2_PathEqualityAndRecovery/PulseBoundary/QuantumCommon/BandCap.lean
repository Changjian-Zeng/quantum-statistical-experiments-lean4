import QuantumCommon.BandTopChart

noncomputable section
namespace QuantumCommon
open Real

variable {n m R N : ℕ} {p q x y w c κ γ g t v a A A' α α' : ℝ}

theorem band_tip_mono {b : Fin (m/2+1)} (h : bandTip m p q x y t v g b A)
    (hA : A ≤ A') : bandTip m p q x y t v g b A' :=
  fun hi hk => (h hi hk).trans hA

theorem band_tips_mono (hc : 0 ≤ c) (hκ : 0 ≤ κ) (h₀ : 0 ≤ A)
    (hA : A ≤ A') (hα : α ≤ α')
    (h : bandTips m p q x y t v a A (c/4*A) (κ*A) α γ w g R N) :
    bandTips m p q x y t v a A' (c/4*A') (κ*A') α' γ w g R N := by
  refine ⟨fun b => band_tip_mono (h.1 b) hA,
    fun b => band_tip_mono (h.2.1 b) (mul_le_mul_of_nonneg_left hA (by positivity)),?_⟩
  intro l hl j hj hfar
  obtain ⟨r,hr⟩ := h.2.2 l hl j hj hfar
  refine ⟨r,fun b => band_tip_mono (hr b) ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hκ)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα (by positivity)))
    (Real.exp_pos _).le (mul_nonneg hκ (h₀.trans hA))

def bandCap (n : ℕ) (p q x y w L t v c : ℝ) (b : Fin (n/2+1)) : ℝ :=
  let h := n-2*b.val
  let i := (t-spinEnergy p n b.val)/spinSlope p/h
  let j := (v-spinEnergy q n b.val)/spinSlope q/h
  w * (L * phaseScale x y h i j) / (4*c)

theorem band_window_min {Z W : ℝ} (hW : 1 ≤ W) (hZ : W ≤ Z)
    (hZ' : Z+W ≤ (n:ℝ)/2) (f : Fin (n/2+1) → ℝ) :
    ∃ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ W ∧
      ∀ j : Fin (n/2+1), |(j.val:ℝ)-Z| ≤ W → f b ≤ f j := by
  classical
  let S := Finset.univ.filter (fun j : Fin (n/2+1) => |(j.val:ℝ)-Z| ≤ W)
  have h₁ := Nat.floor_le (by linarith : 0 ≤ Z)
  have h₂ : 2*⌊Z⌋₊ ≤ n := by exact_mod_cast (show 2*(⌊Z⌋₊:ℝ) ≤ n by linarith)
  have hS : S.Nonempty := by
    refine ⟨⟨⌊Z⌋₊,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change |(⌊Z⌋₊:ℝ)-Z| ≤ W
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one Z],by linarith⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S f hS
  exact ⟨b,(Finset.mem_filter.mp hb).2,
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

end QuantumCommon
