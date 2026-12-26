import QuantumSpectral.UniformEmbedding
import QuantumSpectral.UniformBasis

/-! A common supporting subspace suffices. The compressed commuting family
admits its own basis, so no diagonal coordinates have to be supplied. -/
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m k : ℕ} {S : Set (Space m)}

theorem uniform_support_basis (hs : ∀ X ∈ S, X.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (V : Matrix (Fin m) (Fin k) ℂ) (hv : Vᴴ * V = 1)
    (supp : ∀ X ∈ S, V * Vᴴ * X = X) :
    ∃ U : Matrix (Fin m) (Fin k) ℂ, Uᴴ * U = 1 ∧
      ∀ X ∈ S, ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i) ∧
        X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  let A (X : Space m) := Vᴴ * X * V
  have pos : ∀ Y ∈ A '' S, Y.PosSemidef := by
    rintro _ ⟨X,hX,rfl⟩
    exact (hs X hX).conjTranspose_mul_mul_same V
  have mul (X Y) (hY : Y ∈ S) : A X * A Y = A (X * Y) := by
    unfold A
    rw [Matrix.mul_assoc (Vᴴ * X),← Matrix.mul_assoc V _ V,
      ← Matrix.mul_assoc V Vᴴ, supp Y hY,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ X Y]
  have commute : ∀ X ∈ A '' S, ∀ Y ∈ A '' S, X * Y = Y * X := by
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    rw [mul X Y hY,mul Y X hX,cs X hX Y hY]
  obtain ⟨W,hw,g⟩ := uniform_basis pos commute
  refine ⟨V * W,?_,fun X hX => ?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,hw]
  obtain ⟨d,hd,eq⟩ := g (A X) ⟨X,hX,rfl⟩
  have r := congrArg Matrix.conjTranspose (supp X hX)
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,(hs X hX).isHermitian.eq] at r
  refine ⟨d,hd,?_⟩
  calc
    X = V * A X * Vᴴ := by
      dsimp only [A]
      rw [← Matrix.mul_assoc V,← Matrix.mul_assoc V,supp X hX,Matrix.mul_assoc]
      exact r.symm
    _ = _ := by rw [eq,conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem uniform_subspace_count (hk : 0 < k) (hs : IsCompact S) (hne : S.Nonempty)
    (hp : ∀ X ∈ S, X.PosSemidef) (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (V : Matrix (Fin m) (Fin k) ℂ) (hv : Vᴴ * V = 1)
    (supp : ∀ X ∈ S, V * Vᴴ * X = X) (n : ℕ) :
    ∃ f : Fin ((n+k-1).choose (k-1)) → ↥S, ∀ X ∈ S,
      ZeroInterDuality.matTensorPow X n ≤ ∑ i, ZeroInterDuality.matTensorPow (f i).val n := by
  obtain ⟨U,hu,h⟩ := uniform_support_basis hp cs V hv supp
  exact uniform_support_count hk hs hne U hu h n

end QuantumSpectral

#print axioms QuantumSpectral.uniform_support_basis
#print axioms QuantumSpectral.uniform_subspace_count
