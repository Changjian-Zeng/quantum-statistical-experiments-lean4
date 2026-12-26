import QuantumSpectral.LimitFormula
import QuantumSpectral.HomogeneousScale

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m n : ℕ} {S R : Set (Space m)}

theorem slice_back_at (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (loss : blockLoss S R d r n ≤ b^2) :
    Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n b := by
  have opt := block_optimal ks kr ns nr hs hr d r n
  rw [← left_root S hs, ← right_root R hr] at opt
  obtain ⟨f,hf,l,u⟩ := to_polynomial (ns.image _) (nr.image _) opt
  have bound := (Real.sqrt_le_iff.mpr ⟨hb,loss⟩)
  exact ⟨f,hf,fun Z hz => (l Z hz).trans bound,fun Z hz => (u Z hz).trans bound⟩

theorem slice_back_half (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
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
  apply slice_back_at ks kr ns nr hs hr d r (by positivity)
  apply (loss n (Nat.pos_of_ne_zero hn)).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
  have hh : C ≤ (max 1 (Real.sqrt C))^2 := by
    exact Real.sqrt_le_iff.mp (le_max_right (1:ℝ) (Real.sqrt C)) |>.2
  have hl : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_right₀ hl (by omega)) (by positivity) (sq_nonneg _))
    (by positivity)

theorem slice_back (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    {c : ℝ} (hc : 0 < c)
    (loss : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n : ℕ,
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        n (B*((n:ℝ)+1)^k*c^n) := by
  obtain ⟨C,hC,k,hk⟩ := loss
  exact ⟨max 1 (Real.sqrt C),by positivity,(k+1)/2,slice_back_half ks kr ns nr hs hr d r hc hC hk⟩

end QuantumSpectral

#print axioms QuantumSpectral.slice_back_at
#print axioms QuantumSpectral.slice_back_half
#print axioms QuantumSpectral.slice_back
