import QuantumCommon.GapBad
import QuantumCommon.GapSeries

/-! Mean estimates on rotations of the finite sample grid. -/
namespace QuantumCommon
open scoped Classical
variable {I J : Type} [Fintype I] {q U R N p k : ℕ} {w : J → I → ℝ} {τ H : ℝ}

private theorem far_average (hn : 0 < N) (hp : 0 < p) (hu : 2*(p*N) < U) (x y : ℝ) :
    ∑ b : Fin U, gapSmooth N p (gridArg U b + x - y) = (U:ℝ)*gapMean N p U := by
  simp_rw [add_sub_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun b => gapSmooth N p (gridArg U b + (x-y)))]
  exact gap_average hn hp hu (x-y)

theorem gap_bad_count (hR : 0 < R) (hk : 16*k ≤ R) (hU : 2*R < U) (τ : ℝ)
    (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k) (j : J) :
    (∑ b : Fin U, ((gapBad q U R τ C j b).card : ℝ)) ≤ (U:ℝ)*q/4 := by
  have h (a : Fin q) : (∑ b : Fin U, ∑ y ∈ C j,
      4 * gapSmooth R 1 (gridArg U b + gridArg q a - τ*y)) ≤ (U : ℝ)/4 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, far_average hR (by decide : 0 < 1) (by simpa using hU),
      gap_mean_one hR hU]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    have hh : 16 * ((C j).card : ℝ) ≤ R := by
      exact_mod_cast (show 16 * (C j).card ≤ R by have := hc j; omega)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) U)]
  refine le_trans (Finset.sum_le_sum fun b _ => gap_bad_point (q:=q) hR τ C j b) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem far_full (hn : 0 < N) (hp : 0 < p) (hu : 2*(p*N) < U)
    (S : Fin U → Finset (Fin q)) (y : ℝ) :
    (∑ b : Fin U, ∑ a ∈ S b, gapSmooth N p (gridArg U b + gridArg q a - y)) ≤
      (q:ℝ) * ((U:ℝ)*gapMean N p U) := by
  calc
    _ ≤ ∑ b : Fin U, ∑ a : Fin q, gapSmooth N p (gridArg U b + gridArg q a - y) :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun a _ _ => by unfold gapSmooth; positivity)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [far_average hn hp hu]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem far_point (hR : 0 < R) (hN : N = 32*R) (hp : 0 < p)
    (hU : 2*(p*N) < U) (ht : 0 ≤ τ) (hH : τ * H ≤ 1/(4*(R : ℝ)))
    (x : I → ℝ) (C : J → Finset ℝ) (j : J) (i : I) :
    (∑ b : Fin U, ∑ a ∈ (gapBad q U R τ C j b)ᶜ,
      gapSmooth N p (gridArg U b + gridArg q a - τ*x i)) ≤
      (q:ℝ) * ((U:ℝ)*gapMean N p U) *
        ((if i ∈ missed H x (fun _ => C j) then 1 else 0) +
          (U : ℝ) / N * (1/4)^(2*(p-1))) := by
  have hn : 0 < N := by omega
  have hf := gap_mean_floor hn hp hU
  let S := fun b : Fin U => (gapBad q U R τ C j b)ᶜ
  split
  · refine (far_full hn hp hU S (τ*x i)).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) (le_trans zero_le_one hf))
      (le_add_of_nonneg_right (by positivity))
  · rename_i hi
    rw [zero_add]
    simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    push Not at hi
    obtain ⟨y, hy, hxy⟩ := hi
    have hu : 2*N < U := by
      have hh : N ≤ p*N := Nat.le_mul_of_pos_left N hp
      omega
    let A : ℝ := (1/4)^(2*(p-1))
    have hA : 0 ≤ A := by unfold A; positivity
    calc
      _ ≤ ∑ b : Fin U, ∑ a ∈ S b,
          A * gapSmooth N 1 (gridArg U b + gridArg q a - τ*x i) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a ha => ?_
        have hh : 1/(2*(R:ℝ)) ≤ ‖1 - gapPhase (gridArg U b + gridArg q a - τ*y)‖ := by
          by_contra! hc
          exact (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, y, hy, hc⟩)
        have hd := gap_dirichlet_quarter hR hN (gap_dirichlet_move hR ht hH hxy hh)
        unfold gapSmooth
        rw [show 2*p = 2*(p-1) + 2*1 by omega, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd _) (by positivity)
      _ ≤ A * ((q:ℝ) * ((U:ℝ)*gapMean N 1 U)) := by
        simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (far_full hn (by decide : 0 < 1) (by simpa using hu) S (τ*x i)) hA
      _ = (q:ℝ) * 1 * ((U:ℝ) / N * A) := by rw [gap_mean_one hn hu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)

theorem gap_field_far (hR : 0 < R) (hN : N = 32*R) (hp : 0 < p)
    (hU : 2*(p*N) < U) (ht : 0 ≤ τ) (hH : τ * H ≤ 1/(4*(R : ℝ)))
    (hw : ∀ j i, 0 ≤ w j i) (x : I → ℝ) (C : J → Finset ℝ) (j : J) :
    (∑ b : Fin U, ∑ a ∈ (gapBad q U R τ C j b)ᶜ, gapField N p q U w x τ j b a) ≤
      (U:ℝ) * ((q:ℝ) * gapMean N p U * gapError N p U H x C w j) := by
  let L : ℝ := (q:ℝ) * ((U:ℝ)*gapMean N p U)
  let A : ℝ := (U : ℝ) / N * (1/4)^(2*(p-1))
  let T := missed H x (fun _ => C j)
  calc
    _ = ∑ i, w j i * ∑ b : Fin U, ∑ a ∈ (gapBad q U R τ C j b)ᶜ,
        gapSmooth N p (gridArg U b + gridArg q a - τ*x i) := by
      unfold gapField
      simp_rw [Finset.sum_comm (s := (gapBad q U R τ C j _)ᶜ) (t := Finset.univ),
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    _ ≤ ∑ i, w j i * (L * ((if i ∈ T then 1 else 0) + A)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (far_point hR hN hp hU ht hH x C j i) (hw j i)
    _ = L * ((∑ i ∈ T, w j i) + A * ∑ i, w j i) := by
      have hT : (∑ i ∈ T, w j i) = ∑ i, if i ∈ T then w j i else 0 := by rw [← Finset.sum_filter]; simp
      rw [hT, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      split <;> ring
    _ = _ := by unfold gapError L T A; ring

end QuantumCommon
