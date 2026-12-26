import QuantumSpectral.SliceReverse

/-! Finite-block transfer for compact positive semidefinite families.
Only the two square-root factorizations are needed. No inverse is used. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m n : ℕ} {S R : Set (Space m)}

theorem root_both_psd {X : Space m} (d : ℝ) (h : X.PosSemidef) :
    rootAt d X * (rootAt d X)ᴴ = (Real.exp d : ℂ) • X ∧
    (rootAt d X)ᴴ * rootAt d X = (Real.exp d : ℂ) • X := by
  have hp := h.smul (Complex.zero_le_real.mpr (Real.exp_pos d).le)
  have hh : (rootAt d X)ᴴ = rootAt d X :=
    (CFC.sqrt_nonneg ((Real.exp d : ℂ) • X)).posSemidef.isHermitian
  rw [hh]
  exact ⟨CFC.sqrt_mul_sqrt_self _ hp.nonneg,CFC.sqrt_mul_sqrt_self _ hp.nonneg⟩

open scoped Matrix.Norms.L2Operator in
theorem root_compact_psd (d : ℝ) {S : Set (Space m)} (hs : IsCompact S)
    (hp : ∀ H ∈ S, H.PosSemidef) : IsCompact (rootAt d '' S) := by
  have hc : Continuous (fun H : Space m => (Real.exp d : ℂ) • H) :=
    continuous_id.const_smul (Real.exp d : ℂ)
  refine hs.image_of_continuousOn (CFC.continuousOn_sqrt.comp hc.continuousOn ?_)
  intro H hH
  exact ((hp H hH).smul (Complex.zero_le_real.mpr (Real.exp_pos d).le)).nonneg

theorem left_root_psd (S : Set (Space m)) (hs : ∀ X ∈ S, X.PosSemidef) (d : ℝ) (n : ℕ) :
    leftWords (rootAt d '' S) n = blockRows S d n := by
  rw [leftWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(root_both_psd d (hs X hx)).1,word_scale]

theorem right_root_psd (S : Set (Space m)) (hs : ∀ X ∈ S, X.PosSemidef) (d : ℝ) (n : ℕ) :
    rightWords (rootAt d '' S) n = blockRows S d n := by
  rw [rightWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(root_both_psd d (hs X hx)).2,word_scale]

theorem block_optimal_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (n : ℕ) :
    Allows (blockRows S d n) (blockRows R r n) (blockLoss S R d r n) := by
  unfold blockLoss
  rw [← left_root_psd S hs,← right_root_psd R hr]
  exact words_loss (ns.image _) (root_compact_psd d ks hs) (nr.image _) (root_compact_psd r kr hr) _

theorem polynomial_upper_psd (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) {d r b : ℝ}
    (h : Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n b) :
    blockLoss S R d r n ≤ 4*overhead m n*b^2 := by
  unfold blockLoss
  rw [← left_root_psd S hs,← right_root_psd R hr]
  exact Allows.loss_le (positive_left _ n) (positive_right _ n)
    ((ns.image _).image _) ((nr.image _).image _) (from_polynomial h)

theorem slice_back_at_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (loss : blockLoss S R d r n ≤ b^2) :
    Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n b := by
  have opt := block_optimal_psd ks kr ns nr hs hr d r n
  rw [← left_root_psd S hs, ← right_root_psd R hr] at opt
  obtain ⟨f,hf,l,u⟩ := to_polynomial (ns.image _) (nr.image _) opt
  have bound := (Real.sqrt_le_iff.mpr ⟨hb,loss⟩)
  exact ⟨f,hf,fun Z hz => (l Z hz).trans bound,fun Z hz => (u Z hz).trans bound⟩

theorem slice_back_half_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    {c C : ℝ} (hc : 0 < c) (_hC : 0 < C) {k : ℕ}
    (loss : ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∀ n : ℕ, Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
      n (max 1 (Real.sqrt C) * ((n:ℝ)+1)^((k+1)/2)*c^n) := by
  intro n
  by_cases hn : n = 0
  · subst n
    refine ⟨_,homogeneous_zero m 0,?_,?_⟩
    · intro Z _
      simp
    · intro Z _
      simp
  apply slice_back_at_psd ks kr ns nr hs hr d r (by positivity)
  apply (loss n (Nat.pos_of_ne_zero hn)).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  have hh : C ≤ (max 1 (Real.sqrt C))^2 := by
    exact Real.sqrt_le_iff.mp (le_max_right (1:ℝ) (Real.sqrt C)) |>.2
  have hl : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_right₀ hl (by omega)) (by positivity) (sq_nonneg _))
    (by positivity)

theorem slice_back_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ)
    {c : ℝ} (hc : 0 < c)
    (loss : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n : ℕ,
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        n (B*((n:ℝ)+1)^k*c^n) := by
  obtain ⟨C,hC,k,hk⟩ := loss
  exact ⟨max 1 (Real.sqrt C),by positivity,(k+1)/2,slice_back_half_psd ks kr ns nr hs hr d r hc hC hk⟩

end QuantumSpectral

#print axioms QuantumSpectral.root_both_psd
#print axioms QuantumSpectral.root_compact_psd
#print axioms QuantumSpectral.left_root_psd
#print axioms QuantumSpectral.right_root_psd
#print axioms QuantumSpectral.block_optimal_psd
#print axioms QuantumSpectral.polynomial_upper_psd
#print axioms QuantumSpectral.slice_back_at_psd
#print axioms QuantumSpectral.slice_back_half_psd
#print axioms QuantumSpectral.slice_back_psd
