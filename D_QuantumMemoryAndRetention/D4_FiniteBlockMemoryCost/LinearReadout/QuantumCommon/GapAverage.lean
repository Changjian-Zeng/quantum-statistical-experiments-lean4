import QuantumCommon.GapField
import QuantumCommon.GapMass

/-! Combining a uniform Fourier bound and averaged spatial estimates. -/
namespace QuantumCommon

/-- Sum over labels after averaging the count and the outside weight on the
same family of rotations for each label. -/
theorem gap_sparse_total {J : Type} [Fintype J] {q U M : ℕ} {μ : ℝ}
    (F : J → Fin U → Fin q → ℝ) (S : J → Fin U → Finset (Fin q)) (m σ η : J → ℝ)
    (hm : 0 < M) (hq : q = 4*M) (hu : 0 < U) (hμ : 0 < μ)
    (hp : ∀ j, 0 ≤ m j) (h1 : ∑ j, m j = 1) (hs : ∀ j, 0 ≤ σ j)
    (hF : ∀ j b a, 0 ≤ F j b a)
    (hd : ∀ j, ∑ b, ((S j b).card : ℝ) ≤ (U : ℝ)*q/4)
    (ht : ∀ j, ∑ b, ∑ a ∈ (S j b)ᶜ, F j b a ≤ (U : ℝ)*((q : ℝ)*μ*η j))
    (h0 : ∀ j b, (q : ℝ)*μ*m j ≤ (∑ a, F j b a) + (q : ℝ)*μ*σ j)
    (hf : ∀ j b r, M ≤ r → r < 3*M →
      ‖∑ a, (F j b a : ℂ) * gapPhase (gridArg q a)^r‖ ≤ (q : ℝ)*μ*σ j) :
    1/2 ≤ (2 : ℝ)^(6*M+1) * ((∑ j, σ j) + (∑ j, η j)) := by
  have hq' : 0 < q := by omega
  have hqc : 0 < (q : ℝ)*μ := by positivity
  have hj (j : J) : m j / 2 ≤ (2 : ℝ)^(6*M+1) * (σ j + η j) := by
    let β (b : Fin U) := ∑ a ∈ (S j b)ᶜ, F j b a
    have hall (b : Fin U) :
        (1 - 2 * ((S j b).card : ℝ) / q) * ((q : ℝ)*μ*m j) ≤
          (2 : ℝ)^(6*M+1) * ((q : ℝ)*μ*σ j + β b) := by
      have hβ : ∑ a ∈ (S j b)ᶜ, ‖(F j b a : ℂ)‖ ≤ β b := by
        exact Finset.sum_le_sum fun a _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF j b a)]
      have hh : (q : ℝ)*μ*m j ≤ ‖sparseSum Finset.univ
          (fun a : Fin q => gapPhase (gridArg q a)) (fun a => (F j b a : ℂ)) 0‖ +
          (q : ℝ)*μ*σ j := by
        have hn := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hF j b a)
        simp only [sparseSum, pow_zero, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hn]
        exact h0 j b
      have h := gap_sparse_mass (S j b) (fun a => gapPhase (gridArg q a))
        (fun a => (F j b a : ℂ)) hm (fun a => phase_norm _) (mul_nonneg hqc.le (hs j))
        hβ (mul_nonneg hqc.le (hp j)) hh (hf j b)
      rw [← hq] at h
      exact h
    have hh := gap_rotation_sum (fun b => (S j b).card) β hu hq'
      (mul_nonneg hqc.le (hp j)) (by positivity : (0 : ℝ) ≤ 2^(6*M+1))
      (hd j) (ht j) hall
    apply le_of_mul_le_mul_left _ hqc
    convert hh using 1 <;> ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rwa [← Finset.sum_div, h1, ← Finset.mul_sum, Finset.sum_add_distrib] at h

end QuantumCommon
