import QuantumCommon.Weight

/-! Uniform mass control on arbitrary finite subsets of the dyadic
log-likelihood lattice. Each diagonal coordinate has two geometric
tails, irrespective of the separation of their peaks. -/
namespace QuantumCommon
open Finset
set_option maxHeartbeats 1000000

theorem scale_walk_tail (r : ℤ → ℤ) (hr : Function.Injective r)
    {u M : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) (S : Finset ℤ)
    (hb : ∀ j ∈ S, u * (2:ℝ)^(r j) ≤ M) :
    (∑ j ∈ S, u * (2:ℝ)^(r j)) ≤ 2*M := by
  induction S using Finset.strongInductionOn generalizing M
  rename_i S ih
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    positivity
  obtain ⟨i,hi,hmax⟩ := exists_max_image S r h
  have hs (j : ℤ) (hj : j ∈ S.erase i) : u * (2:ℝ)^(r j) ≤ M/2 := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hlt := (hmax j hj).lt_of_ne (hr.ne hne)
    have hpow : (2:ℝ)^(r j + 1) ≤ 2^(r i) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hpow
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hpow hu).trans (hb i hi)
  have hsmall := ih (S.erase i) (erase_ssubset hi) (M := M/2) (by positivity) hs
  rw [← add_sum_erase S _ hi]
  linarith only [hsmall,hb i hi]

theorem scale_walk_coord {u v M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hb : ∀ j : ℤ, min (u * (2:ℝ)^j) (v * (2:ℝ)^(-j)) ≤ M) (S : Finset ℤ) :
    (∑ j ∈ S, min (u * (2:ℝ)^j) (v * (2:ℝ)^(-j))) ≤ 4*M := by
  let P (j : ℤ) := u * (2:ℝ)^j ≤ v * (2:ℝ)^(-j)
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have h₁ : (∑ j ∈ S.filter P, u * (2:ℝ)^j) ≤ 2*M := by
    apply scale_walk_tail id Function.injective_id hu hM
    intro j hj
    have hh := hb j
    rwa [min_eq_left (show u * (2:ℝ)^j ≤ v * (2:ℝ)^(-j) from (mem_filter.mp hj).2)] at hh
  have h₂ : (∑ j ∈ S.filter (fun j => ¬ P j), v * (2:ℝ)^(-j)) ≤ 2*M := by
    apply scale_walk_tail (fun j => -j) (fun _ _ e => neg_injective e) hv hM
    intro j hj
    have hh := hb j
    have hle : v * (2:ℝ)^(-j) ≤ u * (2:ℝ)^j := le_of_not_ge (mem_filter.mp hj).2
    rwa [min_eq_right hle] at hh
  refine (add_le_add (Finset.sum_le_sum fun j _ => min_le_left _ _)
    (Finset.sum_le_sum fun j _ => min_le_right _ _)).trans ?_
  linarith only [h₁,h₂]

theorem scale_walk_sum {J : Type} [Fintype J] (u v : J → ℝ) (f : ℤ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ j, (∑ i, min (u i * (2:ℝ)^j) (v i * (2:ℝ)^(-j))) ≤ f j ∧
      f j ≤ 2*(∑ i, min (u i * (2:ℝ)^j) (v i * (2:ℝ)^(-j))))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ j, f j ≤ M) (S : Finset ℤ) :
    ∑ j ∈ S, f j ≤ 8 * (Fintype.card J:ℝ) * M := by
  let w (i : J) (j : ℤ) := min (u i * (2:ℝ)^j) (v i * (2:ℝ)^(-j))
  have hp (i : J) (j : ℤ) : 0 ≤ w i j :=
    le_min (mul_nonneg (hu i) (by positivity)) (mul_nonneg (hv i) (by positivity))
  have hm (i : J) (j : ℤ) : w i j ≤ M :=
    (single_le_sum (f := fun l => w l j) (fun l _ => hp l j) (mem_univ i)).trans
      ((h j).1.trans (hb j))
  calc
    _ ≤ ∑ j ∈ S, 2 * ∑ i, w i j := Finset.sum_le_sum fun j _ => (h j).2
    _ = 2 * ∑ i, ∑ j ∈ S, w i j := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ 2 * ∑ _i : J, 4*M := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => scale_walk_coord (hu i) (hv i) hM (hm i) S) (by norm_num)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end QuantumCommon
