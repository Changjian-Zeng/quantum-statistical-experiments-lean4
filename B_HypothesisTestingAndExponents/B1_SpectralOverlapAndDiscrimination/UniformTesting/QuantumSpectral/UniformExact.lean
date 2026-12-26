import QuantumSpectral.UniformAmplify
import QuantumSpectral.UniformMinimum
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr hs hr cs cr


variable {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
  (V : Matrix (Fin m) (Fin k) ℂ) (W : Matrix (Fin m) (Fin l) ℂ)
  (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
  (sv : ∀ X ∈ S, V * Vᴴ * X = X) (sw : ∀ Y ∈ R, W * Wᴴ * Y = Y)
include hk hl hv hw sv sw

theorem supported_amplification (d r : ℝ) (n : ℕ) :
    ∃ (x : S) (y : R), ∀ j : ℕ, 0 < j →
      (blockLoss S R d r n /
        (2 * ((n+k-1).choose (k-1) : ℝ) * ((n+l-1).choose (l-1) : ℝ)))^j ≤
          blockLoss {x.val} {y.val} d r (j*n) := by
  obtain ⟨f,hf⟩ := uniform_subspace_count hk ks ns hs cs V hv sv n
  obtain ⟨g,hg⟩ := uniform_subspace_count hl kr nr hr cr W hw sw n
  have : NeZero ((n+k-1).choose (k-1)) := ⟨(Nat.choose_pos (by omega)).ne'⟩
  have : NeZero ((n+l-1).choose (l-1)) := ⟨(Nat.choose_pos (by omega)).ne'⟩
  simpa only [Fintype.card_fin] using cover_amplification ns nr hs hr d r n f g
    (fun i j => cs _ (f i).property _ (f j).property)
    (fun i j => cr _ (g i).property _ (g j).property) hf hg

theorem supported_exact (d r : ℝ) {u : ℝ}
    (lim : Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u))
    (n : ℕ) (hn : 0 < n) :
    blockLoss S R d r n ≤
      2 * ((n+k-1).choose (k-1) : ℝ) * ((n+l-1).choose (l-1) : ℝ) * u^n := by
  obtain ⟨x,y,h⟩ := supported_amplification ks kr ns nr hs hr cs cr hk hl V W hv hw sv sw d r n
  have nn := blockLoss_nonneg_psd ks kr ns nr hs hr d r
  have hu := ge_of_tendsto lim (Eventually.of_forall fun i => Real.rpow_nonneg (nn i) _)
  have lk := Nat.choose_pos (show k-1 ≤ n+k-1 by omega)
  have ll := Nat.choose_pos (show l-1 ≤ n+l-1 by omega)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 2 * ((n+k-1).choose (k-1) : ℝ) *
    ((n+l-1).choose (l-1) : ℝ))).mp (amplify_to_limit hn nn hu lim fun j hj =>
      (h j hj).trans (blockLoss_pair_le_psd ks kr ns nr hs hr d r x y (j*n)))

omit hk hl hv hw sv sw in
theorem exact_amplification (hm : 0 < m) (d r : ℝ) (n : ℕ) :
    ∃ (x : S) (y : R), ∀ j : ℕ, 0 < j →
      (blockLoss S R d r n / (2 * ((n+m-1).choose (m-1) : ℝ)^2))^j ≤
          blockLoss {x.val} {y.val} d r (j*n) := by
  simp only [pow_two,← mul_assoc]
  exact supported_amplification ks kr ns nr hs hr cs cr hm hm 1 1
    (by simp) (by simp) (by simp) (by simp) d r n

omit hk hl hv hw sv sw in
theorem exact_hardest (hm : 0 < m) (d r : ℝ) :
    ∃ x : S, ∃ y : R, ∃ u : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ))) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u) ∧
      ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ 2 * ((n+m-1).choose (m-1) : ℝ)^2 * u^n := by
  obtain ⟨x,y,u,h,e,_⟩ := uniform_hardest ks kr ns nr hs hr cs cr d r
  refine ⟨x,y,u,h,e,fun n hn => ?_⟩
  rw [pow_two, ← mul_assoc]
  exact supported_exact ks kr ns nr hs hr cs cr hm hm 1 1
    (by simp) (by simp) (by simp) (by simp) d r e n hn

end QuantumSpectral

#print axioms QuantumSpectral.supported_amplification
#print axioms QuantumSpectral.supported_exact
#print axioms QuantumSpectral.exact_amplification
#print axioms QuantumSpectral.exact_hardest
