import JointColumns
import CommonFrame
import MergedColumns

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d m : ℕ}
structure Writeback (X : I → Mat (Fin d)) (Y T P : I → Mat (Fin m))
    (w : I → ℝ) (t r E : ℝ) (A B : Type) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] where
  V : Matrix (Fin m) A ℂ
  g : A → I
  v : A → ℝ
  U : Matrix (Fin m) B ℂ
  e : B → Edge I
  a : B → ℝ
  b : B → ℝ
  rows : grouped (Vᴴ * V) g
  edges : grouped (Uᴴ * U) e
  unit : ∀ k, ((Uᴴ * U) k k).re = 1
  pos : ∀ j, 0 < v j
  left : ∀ k, 0 < a k
  right : ∀ k, 0 < b k
  cap : ∀ k, max (a k) (b k) ≤ r
  level : ∀ j, t ≤ v j
  rest : ∀ i, groupProjection V g i = T i - P i
  pair : ∀ p, U * mask e p * Uᴴ = jointBlock X T p.val.1 p.val.2
  eigen : ∀ j, ((w (g j):ℂ) • Y (g j)) *ᵥ (fun i => V i j) =
    (v j:ℂ) • (fun i => V i j)
  common : ∀ i,
    spectralPart U (fun k => (e k).val.1) a i + spectralPart U (fun k => (e k).val.2) b i =
      ∑ j, ((w i:ℂ) • Y i) * jointBlock X T i j
  effect : ∀ M : I → Mat (Fin m), (∀ i, (M i).PosSemidef ∧ (1-M i).PosSemidef) →
    ∑ i, |(M i * ((w i:ℂ) • Y i - combinedRows V g v U e a b i)).trace.re| ≤ E

variable {H J : Type} {K : J → Type} [Fintype H] [Fintype J] [DecidableEq J]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {Z : ∀ i, Matrix H (K i) ℂ}

omit [Fintype J] [∀ i, Fintype (K i)] in
theorem joined_grouped (h : ∀ i, (Z i)ᴴ * Z i = 1) :
    grouped ((joinFrame Z)ᴴ * joinFrame Z) Sigma.fst := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  change i = j at e
  subst j
  change ((Z i)ᴴ * Z i) a b = if (⟨i,a⟩ : Σ i, K i) = ⟨i,b⟩ then 1 else 0
  rw [h]
  simp [Matrix.one_apply]

omit [Fintype H] in
theorem joined_block (Z : ∀ i, Matrix H (K i) ℂ) (j : J) :
    joinFrame Z * mask (Sigma.fst : (Σ i, K i) → J) j * (joinFrame Z)ᴴ = frameBlock Z j := by
  ext a b
  rw [mask,Matrix.mul_apply,Fintype.sum_sigma]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,joinFrame,Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp [frameBlock,Matrix.mul_apply]
  · intro k _ hk
    simp [hk]
  simp

omit [Fintype I] in
theorem joined_part (Z : ∀ i, Matrix H (K i) ℂ) (x : ∀ i, K i → ℝ)
    (Q : J → Mat H) (h : ∀ i, Q i * Z i = Z i * diagonal (fun k => (x i k:ℂ)))
    (f : J → I) (i : I) :
    spectralPart (joinFrame Z) (fun a => f a.1) (fun a => x a.1 a.2) i =
      ∑ j, if f j = i then Q j * frameBlock Z j else 0 := by
  ext a b
  rw [spectralPart,Matrix.mul_apply,Fintype.sum_sigma,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : f j = i
  · rw [ite_eq_left e,frameBlock,← Matrix.mul_assoc,h]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [joinFrame,Matrix.mul_diagonal,Matrix.of_apply,conjTranspose_apply,ite_eq_left e]
  simp [joinFrame,e]

end MultipleDecisions
