import LatticeReturn.Moments

noncomputable section
namespace GaussianCuts
open LatticeReturn Real Finset
set_option maxHeartbeats 1000000

def average (E : Step) (n : ℕ) (g : ℤ → ℝ) :=
  ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * g (E.value w)

theorem sum_grid (E : Step) (n : ℕ) (g : ℤ → ℝ) (S : Finset ℤ)
    (hS : ∀ w : Fin n → E.I, E.value w ∈ S) :
    ∑ a ∈ S, E.mass 0 n a * g a = average E n g := by
  simp only [Step.mass,Finset.sum_mul,Step.prob_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm,average]
  exact Finset.sum_congr rfl fun w _ => by simp [hS w]

theorem sum_grid_one (E : Step) (n : ℕ) (S : Finset ℤ)
    (hS : ∀ w : Fin n → E.I, E.value w ∈ S) :
    ∑ a ∈ S, E.mass 0 n a = 1 := by
  have e := sum_grid E n (fun _ => 1) S hS
  simp only [mul_one,average] at e
  rw [e,← Fintype.prod_sum (κ := fun _ : Fin n => E.I) (fun _ i => E.p i)]
  simp [E.total]

theorem obstruction (C D : Step) (n m : ℕ) (B r : ℝ)
    (g : ℤ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (z : ℤ) (hp : 0 < g z) (hz : |(z:ℝ)| ≤ r)
    (inside : ∀ a : ℤ, |(a:ℝ)| ≤ r → exp B * D.mass 0 m a + (n:ℝ)⁻¹ < C.mass 0 n a)
    (outside : ∀ a : ℤ, r < |(a:ℝ)| → exp B * g a ≤ (n:ℝ)⁻¹ * g z) :
    exp B * average D m g < average C n g := by
  let S : Finset ℤ := insert z ((univ.image (C.value (n:=n))) ∪ (univ.image (D.value (n:=m))))
  have hC : ∀ w : Fin n → C.I, C.value w ∈ S := fun w =>
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ w)))
  have hD : ∀ w : Fin m → D.I, D.value w ∈ S := fun w =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ w)))
  let e := (n:ℝ)⁻¹ * g z
  have e0 : 0 ≤ e := by unfold e; positivity
  have H : ∀ a : ℤ, exp B * (D.mass 0 m a * g a) + (if z=a then e else 0) ≤
      C.mass 0 n a * g a + D.mass 0 m a * e := by
    intro a
    have hn := D.mass_nonneg 0 m a
    have ht := mul_nonneg hn e0
    by_cases h : |(a:ℝ)| ≤ r
    · have h1 := mul_le_mul_of_nonneg_right (inside a h).le (hg a)
      by_cases he : z=a
      · subst a
        rw [if_pos rfl]
        unfold e at *
        linarith
      rw [if_neg he]
      linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n)) (hg a)]
    · have hne : z ≠ a := by rintro rfl; exact h hz
      rw [if_neg hne,add_zero]
      have h1 := mul_le_mul_of_nonneg_left (outside a (not_le.mp h)) hn
      have h2 := mul_nonneg (C.mass_nonneg 0 n a) (hg a)
      unfold e
      linarith
  have hz' : z ∈ S := mem_insert_self _ _
  have strict : exp B * (D.mass 0 m z * g z) + (if z=z then e else 0) <
      C.mass 0 n z * g z + D.mass 0 m z * e := by
    rw [if_pos rfl]
    apply lt_of_lt_of_le _ (le_add_of_nonneg_right (mul_nonneg (D.mass_nonneg 0 m z) e0))
    unfold e
    linarith only [mul_lt_mul_of_pos_right (inside z hz) hp]
  have h := sum_lt_sum (s:=S) (fun i _ => H i) ⟨z,hz',strict⟩
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_grid D m g S hD,
    sum_grid C n g S hC,← Finset.sum_mul,sum_grid_one D m S hD,one_mul] at h
  simpa [hz'] using h

end GaussianCuts