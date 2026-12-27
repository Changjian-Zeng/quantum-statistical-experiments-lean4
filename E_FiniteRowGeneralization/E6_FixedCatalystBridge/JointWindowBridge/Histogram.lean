import FcbJoint.FrequencyLaw

noncomputable section
namespace LieMemory
open Real
variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

def symbolHit (j i : α) : ℝ := if j = i then 1 else 0

def histogram (w : Fin m → α) (j : α) := (∑ i, symbolHit j (w i)) / m

def signedScore (P : α → ℝ) (u : α × Bool) (i : α) :=
  if u.2 then symbolHit u.1 i - P u.1 else P u.1 - symbolHit u.1 i

theorem score_bounded {P : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    (u : α × Bool) (i : α) : |signedScore P u i| ≤ 1 := by
  have h : P u.1 ≤ 1 := (Finset.single_le_sum (f := P)
    (fun i _ => hp i) (Finset.mem_univ u.1)).trans_eq p1
  have a := hp u.1
  rw [abs_le]
  unfold signedScore symbolHit
  split_ifs <;> constructor <;> linarith

omit [DecidableEq α] in
theorem score_zero_aux {P : α → ℝ} (p1 : ∑ i, P i = 1)
    (j : α) : ∑ i, P i * P j = P j := by rw [← Finset.sum_mul,p1,one_mul]

theorem score_centered {P : α → ℝ} (p1 : ∑ i, P i = 1)
    (u : α × Bool) : ∑ i, P i * signedScore P u i = 0 := by
  have a : ∑ i, P i * symbolHit u.1 i = P u.1 := by simp [symbolHit]
  cases h : u.2 <;>
    simp [signedScore,h,mul_sub,Finset.sum_sub_distrib,a,score_zero_aux p1]

theorem score_witness {P : α → ℝ} (hm : 0 < m)
    {r : ℝ} (hr : 0 ≤ r) {w : Fin m → α} (miss : ¬ ‖histogram w - P‖ ≤ r) :
    ∃ u, m*r ≤ ∑ i, signedScore P u (w i) := by
  rw [pi_norm_le_iff_of_nonneg hr] at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  rw [Pi.sub_apply,Real.norm_eq_abs,lt_abs] at hj
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rcases hj with hj | hj
  · refine ⟨(j,true),?_⟩
    simp only [signedScore,ite_true,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have b := (lt_div_iff₀ hm').mp (lt_sub_iff_add_lt.mp hj)
    linarith
  refine ⟨(j,false),?_⟩
  simp only [signedScore,Bool.false_eq_true,ite_false,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : histogram w j < P j - r := by linarith
  have b := (div_lt_iff₀ hm').mp h
  linarith

theorem histogram_tail {P : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (s : Set (Fin m → α))
    (bad : ∀ w ∈ s, ¬ ‖histogram w - P‖ ≤ r) :
    predMass s (productLaw m P) ≤ (2 * Fintype.card α) * exp (-(m*r^2/2)) := by
  have h := frequency_tail hp p1 (score_bounded hp p1) (score_centered p1) hr s
    (fun w hw => score_witness hm hr (bad w hw))
  simpa [Fintype.card_prod,mul_comm] using h

theorem histogram_exponent {P : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    (hm : 0 < m) {r t : ℝ} (hr : 0 ≤ r) (s : Set (Fin m → α))
    (bad : ∀ w ∈ s, ¬ ‖histogram w - P‖ ≤ r)
    (scale : t + log (2 * Fintype.card α) ≤ m*r^2/2) :
    predMass s (productLaw m P) ≤ exp (-t) := by
  refine (histogram_tail hp p1 hm hr s bad).trans ?_
  rcases (show 0 ≤ (2:ℝ) * Fintype.card α by positivity).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact (exp_pos _).le
  rw [← exp_log h,← exp_add,exp_le_exp]
  linarith

end LieMemory
