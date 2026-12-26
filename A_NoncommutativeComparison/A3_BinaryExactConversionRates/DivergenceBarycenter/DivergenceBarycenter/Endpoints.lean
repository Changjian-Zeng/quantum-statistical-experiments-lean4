import DivergenceBarycenter.Compact
import DivergenceBarycenter.Variance

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  {s : K → EReal} {t : EReal}

theorem endpoint_parameter (hs : Measurable s) (ht : t = ⊤ ∨ t = ⊥)
    (h : Matches μ s (fun _ => 1) t 1 H) : ∀ᵐ k ∂μ, s k = t := by
  have m : Mean μ (fun k => w (s k) (1/2) 1) 0 := by
    have a := (moments hs measurable_const
      (M := 1) (fun _ => ⟨zero_le_one,le_rfl⟩) h).1 _ half_mem
    have e : w t (1/2) 1 = 0 := by rcases ht with rfl|rfl <;> simp [w]
    exact e ▸ (show Mean μ _ _ from a)
  have ends : ∀ᵐ k ∂μ, s k = ⊤ ∨ s k = ⊥ := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun k => w_nonneg (s k)) m.1).mp m.2]
      with k hk
    generalize s k = u at hk ⊢
    induction u using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => exact ((w_pos r).ne' hk).elim
  have a := h _ half_mem
  rcases ht with rfl|rfl
  · have e := Mean.rigid a (mean_const μ _) (by
      filter_upwards [ends] with k hk
      rcases hk with hk|hk <;> simp [hk,H])
    filter_upwards [ends,e] with k hk he
    rcases hk with hk|hk
    · exact hk
    · simp [hk,H] at he
  · have e := Mean.rigid (mean_const μ _) a (by
      filter_upwards [ends] with k hk
      rcases hk with hk|hk <;> simp [hk,H])
    filter_upwards [ends,e] with k hk he
    rcases hk with hk|hk
    · simp [hk,H] at he
    · exact hk

def extremum (t : EReal) (x y : ℝ) := if t = ⊤ then max x y else min x y

theorem endpoint_coordinate {x : K → ℝ} {y : ℝ} (hy : 0 ≤ y) (h : Mean μ x y)
    (flags : ∀ n m : ℕ, Mean μ (fun k => extremum t (n*x k) m) (extremum t (n*y) m)) :
    ∀ᵐ k ∂μ, x k = y := by
  have le (n m : ℕ) : ∀ᵐ k ∂μ, (n:ℝ)*y < m → (n:ℝ)*x k ≤ m := by
    by_cases a : (n:ℝ)*y < m
    · have e := flags n m
      by_cases b : t = ⊤
      · simp only [extremum,b,ite_true,max_eq_right a.le] at e
        have z := (mean_const μ _).rigid e (Eventually.of_forall fun _ => le_max_right _ _)
        filter_upwards [z] with k hk
        exact fun _ => (le_max_left _ _).trans hk.ge
      · simp only [extremum,b,ite_false,min_eq_left a.le] at e
        have z := e.rigid (h.scale n) (Eventually.of_forall fun _ => min_le_left _ _)
        filter_upwards [z] with k hk
        exact fun _ => hk.ge.trans (min_le_right _ _)
    · exact Eventually.of_forall fun _ h' => (a h').elim
  apply h.rigid (mean_const μ _)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (le n))] with k hk
  by_contra! e
  obtain ⟨n,a,b,hn,h₁,h₂⟩ := real_gap e
  have ge : b ≤ a := by
    exact_mod_cast (show (b:ℝ) ≤ a by linarith [mul_nonneg (Nat.cast_nonneg n) hy])
  have u := hk n (a-b) (by rw [Nat.cast_sub ge]; exact h₁)
  rw [Nat.cast_sub ge] at u
  exact h₂.not_ge u

end DivergenceBarycenter
