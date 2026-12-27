import AcoTPositive

namespace ArithmeticCriticalObstruction
open Set Filter Topology

scoped notation "stepBase" => (fun q : ℕ => 1 + 1 / (q:ℝ))

scoped notation "sliceBase" => (fun q : ℕ => stepBase q ^ q)

def sliceCount (q : ℕ) : ℕ := (2*q-1)/3 - q/3

scoped notation "sliceMarks" => (fun q : ℕ =>
  Finset.image (fun p => stepBase q ^ p) (Finset.Ioc (q/3) ((2*q-1)/3)))

def SliceCorrect (u : ℝ) (A : Set ℝ) : Prop :=
  ∀ b : ℚ, (u,(b:ℝ)) ∈ Omega → ((b:ℝ) ∈ A ↔ Accept (u,(b:ℝ)))

theorem step_gt {q : ℕ} (hq : 3 ≤ q) : 1 < stepBase q := by
  have h : 0 < q := by omega
  exact lt_add_of_pos_right _ (by positivity)

theorem step_rational (q : ℕ) : ∃ a : ℚ, (a:ℝ) = stepBase q :=
  ⟨1+1/(q:ℚ),by simp⟩

theorem slice_rational (q : ℕ) : ∃ a : ℚ, (a:ℝ) = sliceBase q := by
  obtain ⟨a,ha⟩ := step_rational q
  exact ⟨a^q,by rw [Rat.cast_pow,ha]⟩

theorem slice_bounds {q : ℕ} (hq : 3 ≤ q) : 2 < sliceBase q ∧ sliceBase q < 3 := by
  have hq' : 0 < q := by omega
  have hp : 0 < (q:ℝ) := by positivity
  let d := 1 / (q:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : (q:ℝ) * d = 1 := by unfold d; field_simp
  change 2 < (1+d)^q ∧ (1+d)^q < 3
  constructor
  · have h₁ := one_add_mul_le_pow (by linarith : -2 ≤ d) (q-1)
    have h₂ : 0 < (↑(q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
    have h₃ : (↑(q-1:ℕ):ℝ) + 1 = q := by exact_mod_cast Nat.sub_add_cancel hq'
    calc
      _ = 1 + ((↑(q-1:ℕ):ℝ) + 1) * d := by rw [h₃,he]; norm_num
      _ < (1 + (↑(q-1:ℕ):ℝ) * d) * (1+d) := by nlinarith [mul_pos h₂ (mul_pos hd hd)]
      _ ≤ (1+d)^(q-1)*(1+d) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel hq']
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+d)
    (by linarith [Real.add_one_le_exp d] : 1+d ≤ Real.exp d) q
  rw [← Real.exp_nat_mul,he] at h
  exact h.trans_lt Real.exp_one_lt_three

theorem slice_marks_card {q : ℕ} (hq : 3 ≤ q) : (sliceMarks q).card = sliceCount q := by
  have hi : Function.Injective (fun p : ℕ => stepBase q ^ p) :=
    (strictMono_nat_of_lt_succ (fun n => pow_lt_pow_right₀ (step_gt hq) (Nat.lt_succ_self n))).injective
  dsimp only
  rw [Finset.card_image_of_injective _ hi,Nat.card_Ioc]
  rfl

theorem slice_count_unbounded (N : ℕ) : ∃ q : ℕ, 3 ≤ q ∧ N < sliceCount q :=
  ⟨3*(N+2), by omega, by unfold sliceCount; omega⟩

theorem slice_mark {q : ℕ} (hq : 3 ≤ q) {v : ℝ} (hv : v ∈ sliceMarks q) :
    (sliceBase q,v) ∈ RatRegion ∧ Accept (sliceBase q,v) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  have hp' := Finset.mem_Ioc.mp hp
  have hw := step_gt hq
  obtain ⟨a,ha⟩ := step_rational q
  refine ⟨⟨⟨(slice_bounds hq).1,(slice_bounds hq).2,?_,?_⟩,?_⟩,
    accept_pow hw _ _ (by omega)⟩
  · change stepBase q ^ q < (stepBase q ^ p)^3
    rw [← pow_mul]
    exact pow_lt_pow_right₀ hw (by omega)
  · change (stepBase q ^ p)^3 < (stepBase q ^ q)^2
    rw [← pow_mul,← pow_mul]
    exact pow_lt_pow_right₀ hw (by omega)
  change RatPoint (stepBase q ^ q,stepBase q ^ p)
  rw [← ha]
  exact rat_point_pow a p q

end ArithmeticCriticalObstruction

