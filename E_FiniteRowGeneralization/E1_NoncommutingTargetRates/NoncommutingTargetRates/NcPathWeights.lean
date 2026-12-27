import NcPathTree

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}

structure PathWeights (D : Type) [Fintype D] {T : Type} [Preorder T] (m l g h : ℕ)
    (γ : T → ℝ) (z : T) (E : ℝ) : Prop where
  pos : ∀ t, 0 < γ t
  half : ∀ t, γ t < 1/2
  order : l ≤ g
  growth : 1 ≤ E
  weight : ∀ k, 1 ≤ PathWeight D (γ z) k
  cap : ∀ k, k ≤ 4*h+5 → PathCap D m l g (PathWeight D (γ z) k) E
  terminal : ∀ t, t < z → ∀ k, k ≤ 4*h+5 →
    (1 + DimCd (Fintype.card D) * PathWeight D (γ z) k * γ t)^m ≤ E

omit [DecidableEq D] in
theorem ChoiceData.path [Nonempty D] (c : ChoiceData T D h a ε γ b s) (ha : 0 < a)
    {δ ρ : ℝ} (hd : 0 ≤ δ) (hq : δ ≤ ρ) (hr : ρ ≤ s)
    (hl : (l:ℝ) ≤ m*δ) (hg : (g:ℝ) ≤ m*ρ) (ho : l ≤ g) (z : T) :
    PathWeights D m l g h γ z (exp (m*ChoiceGap h a)) := by
  have hh (k : ℕ) : 1 ≤ PathWeight D (γ z) k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (dim_cd_one _)) (c.rate z)
  refine ⟨c.pos,c.half,ho,
    Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (choice_gap_pos h ha).le),
    hh,fun k hk => ⟨hh k,c.series_at hd hq hr hl hg (hh k) (c.weight z k hk)⟩,?_⟩
  intro t ht k hk
  exact c.terminal ht m (hh k)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (dim_cd_one _) hk)
      (zero_le_one.trans (c.rate z)))

theorem PathWeights.down (p : PathWeights D m l g h γ z E)
    (f : PathFrame D U Q) (A : Super m D Unit Unit) (hk : k ≤ 4*h+4)
    (ha : Nu (PathWeight D (γ z) (k+2)) A ≤ B) :
    Nu (PathWeight D (γ z) k) (PathDown l f A) ≤ B * E := by
  apply path_down_bound f A (p.weight k) _ p.order
  · rw [path_weight_succ,path_weight_succ]
    exact ha
  · rw [path_weight_succ]
    exact p.cap _ (by omega)

end NoncommutingTargetRates
