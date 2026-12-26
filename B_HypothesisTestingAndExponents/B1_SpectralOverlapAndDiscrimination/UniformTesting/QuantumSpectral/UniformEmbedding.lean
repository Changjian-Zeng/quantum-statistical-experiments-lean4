import QuantumSpectral.UniformCount

/-! Only the dimension of a common supporting space enters the count. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {m k : ℕ} {S : Set (Space m)}

private theorem lift_compression (U : Matrix (Fin m) (Fin k) ℂ) (n : ℕ) :
    ∃ V : Matrix (Fin (m^n)) (Fin (k^n)) ℂ, ∀ X : Space k,
      matTensorPow (U * X * Uᴴ) n = V * matTensorPow X n * Vᴴ := by
  induction n with
  | zero =>
    refine ⟨(1 : Space 1),fun X => ?_⟩
    change (1 : Space 1) = 1 * 1 * (1 : Space 1)ᴴ
    simp
  | succ n ih =>
    obtain ⟨V,hV⟩ := ih
    refine ⟨matTensorRect V U,fun X => ?_⟩
    change matTensor (matTensorPow (U * X * Uᴴ) n) (U * X * Uᴴ) =
      matTensorRect V U * matTensor (matTensorPow X n) X * (matTensorRect V U)ᴴ
    rw [hV,matTensor_eq_rect,matTensor_eq_rect,
      matTensorRect_conjTranspose,matTensorRect_mul,matTensorRect_mul]

/-- Transport a representative system through a fixed rectangular embedding.
The image may be supported on a proper subspace of the ambient space. -/
theorem uniform_embedding {R : Set (Space k)} (U : Matrix (Fin m) (Fin k) ℂ)
    {I : Type} [Fintype I] (n : ℕ) (f : I → ↥R)
    (hf : ∀ X ∈ R, matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n)
    (hS : S = (fun X => U * X * Uᴴ) '' R) :
    ∃ g : I → ↥S, ∀ X ∈ S, matTensorPow X n ≤ ∑ i, matTensorPow (g i).val n := by
  obtain ⟨V,hV⟩ := lift_compression U n
  refine ⟨fun i => ⟨U * (f i).val * Uᴴ,by rw [hS]; exact ⟨_,(f i).property,rfl⟩⟩,?_⟩
  intro X hX
  rw [hS] at hX
  obtain ⟨Y,hY,rfl⟩ := hX
  simp only [hV,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp (hf _ hY)).mul_mul_conjTranspose_same _

theorem uniform_support_count (hk : 0 < k) (hs : IsCompact S) (hne : S.Nonempty)
    (U : Matrix (Fin m) (Fin k) ℂ) (hu : Uᴴ * U = 1)
    (h : ∀ X ∈ S, ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (n : ℕ) :
    ∃ f : Fin ((n+k-1).choose (k-1)) → ↥S, ∀ X ∈ S,
      matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n := by
  let A : Space m → Space k := fun X => Uᴴ * X * U
  have ca : Continuous A := by unfold A; fun_prop
  have comp (X : Space m) (hX : X ∈ S) : ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i) ∧
      A X = diagonal (fun i => (d i : ℂ)) ∧ X = U * A X * Uᴴ := by
    obtain ⟨d,hd,hD⟩ := h X hX
    have eq : A X = diagonal (fun i => (d i : ℂ)) := by
      unfold A
      rw [hD,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
        Matrix.mul_assoc,hu,Matrix.mul_one]
    exact ⟨d,hd,eq,by rw [eq];exact hD⟩
  have rep : ∀ Y ∈ A '' S, ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i) ∧
      Y = (1 : Space k) * diagonal (fun i => (d i : ℂ)) * (1 : Space k)ᴴ := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨d,hd,e,_⟩ := comp X hX
    exact ⟨d,hd,by simpa using e⟩
  obtain ⟨f,hf⟩ := uniform_count hk (hs.image ca) (hne.image A) 1 (by simp) rep n
  refine uniform_embedding U n f hf ?_
  ext X
  constructor
  · intro hX
    obtain ⟨_,_,_,e⟩ := comp X hX
    exact ⟨A X,⟨X,hX,rfl⟩,e.symm⟩
  · rintro ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    obtain ⟨_,_,_,e⟩ := comp Y hY
    change U * A Y * Uᴴ ∈ S
    rwa [← e]

end QuantumSpectral

#print axioms QuantumSpectral.uniform_embedding
#print axioms QuantumSpectral.uniform_support_count
