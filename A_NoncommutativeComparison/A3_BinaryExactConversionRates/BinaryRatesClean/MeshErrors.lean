import ScaleChoice
noncomputable section
namespace WordFixed
open Real Filter

theorem mesh_error (L B : ℝ) :
    ∃ (D : ℝ) (k₀ : ℕ), ∀ (k : ℕ), k₀ ≤ k → 2 ≤ k →
      ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        let h := (1:ℝ)/k
        let d := D/k*n
        0 < h ∧ h*L ≤ 1/5 ∧ 0 ≤ d ∧ h*(n*B-t) ≤ d ∧ n*(5*h*L^2) ≤ d := by
  obtain ⟨k₀,h₀⟩ := exists_nat_gt (5*L)
  let D := max (5*L^2) B
  have hD : 0 ≤ D := (show 0 ≤ 5*L^2 by positivity).trans (le_max_left _ _)
  refine ⟨D,k₀,?_⟩
  intro k hk hk2 n t ht
  dsimp only
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have l : 5*L < (k:ℝ) := h₀.trans_le (Nat.cast_le.mpr hk)
  have np : 0 ≤ (n:ℝ) := by positivity
  have ip : 0 ≤ (k:ℝ)⁻¹ := by positivity
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ kp).mpr (by linarith)
  · have a : (n:ℝ)*B-t ≤ n*D :=
      (sub_le_self _ ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) np)
    simp only [div_eq_mul_inv,one_mul]
    linarith only [mul_le_mul_of_nonneg_left a ip]
  · have a : 5*L^2 ≤ D := le_max_left _ _
    simp only [div_eq_mul_inv,one_mul]
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg np ip)]

theorem env_cutoff (ε : ℝ) (he : 0 < ε) (p q : ℕ) (M : ℕ) :
    ∃ M' : ℕ, M ≤ M' ∧ ∀ n : ℕ, M' ≤ n → ∀ e : ℕ, 0 < e →
      e ≤ (n+1)^p*(n+1)^q → log (e:ℝ) ≤ ε*n/2 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (RegularBridge.log_small (show 0 < 2*ε by positivity) ((p:ℝ)+q))
  refine ⟨max M k,le_max_left _ _,?_⟩
  intro n hn e ep he'
  have hl := hk n ((le_max_right _ _).trans hn)
  have h : (e:ℝ) ≤ ((n:ℝ)+1)^p * ((n:ℝ)+1)^q := by exact_mod_cast he'
  have a := log_le_log (Nat.cast_pos.mpr ep) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,← add_mul] at a
  linarith only [a,hl]

end WordFixed
#print axioms WordFixed.mesh_error
#print axioms WordFixed.env_cutoff
