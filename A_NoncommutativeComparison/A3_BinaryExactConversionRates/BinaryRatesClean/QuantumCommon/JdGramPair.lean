import QuantumCommon.JdGram

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {δ : Fin 2 → Type}

def jdGramScaled (t : ℝ) (G : Sq (Σ i, δ i)) : Sq (Σ i, δ i) :=
  Matrix.of fun x y => ((if x.1 = y.1 then 1 else t⁻¹ : ℝ) : ℂ) * G x y

def jdGramPart (G : Sq (Σ i, δ i)) (i j : Fin 2) : Matrix (δ i) (δ j) ℂ :=
  G.submatrix (Sigma.mk i) (Sigma.mk j)

theorem jdGram_herm {G : Sq (Σ i, δ i)} (h : G.IsHermitian) (t : ℝ) :
    (jdGramScaled t G).IsHermitian := by
  ext x y : 1
  simp only [Matrix.conjTranspose_apply, jdGramScaled, Matrix.of_apply, star_mul]
  have e : star (G y x) = G x y := congrArg (fun A => A x y) h.eq
  by_cases u : x.1 = y.1
  · simp [u, e]
  · simp [u, Ne.symm u, e, mul_comm]

variable [∀ i, Fintype (δ i)]

theorem jdGram_quad (G : Sq (Σ i, δ i)) (t : ℝ) (v : (Σ i, δ i) → ℂ) :
    (star v ⬝ᵥ (jdGramScaled t G *ᵥ v)) =
      ∑ i, ∑ j, ((if i = j then 1 else t⁻¹ : ℝ) : ℂ) *
        (star (fun a => v ⟨i,a⟩) ⬝ᵥ (jdGramPart G i j *ᵥ (fun b => v ⟨j,b⟩))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.star_apply, jdGramScaled,
    Matrix.of_apply, jdGramPart, submatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem jdGram_cross {G : Sq (Σ i, δ i)} (h : G.IsHermitian) (x : δ 0 → ℂ) (y : δ 1 → ℂ) :
    (star y ⬝ᵥ (jdGramPart G 1 0 *ᵥ x)).re = (star x ⬝ᵥ (jdGramPart G 0 1 *ᵥ y)).re := by
  have he : (jdGramPart G 0 1)ᴴ = jdGramPart G 1 0 := by
    ext a b : 1
    exact congrArg (fun A => A ⟨1,a⟩ ⟨0,b⟩) h.eq
  have hs : star (star x ⬝ᵥ (jdGramPart G 0 1 *ᵥ y)) =
      star y ⬝ᵥ (jdGramPart G 1 0 *ᵥ x) := by
    calc
      _ = star (jdGramPart G 0 1 *ᵥ y) ⬝ᵥ x := (star_dotProduct _ _).symm
      _ = _ := by rw [star_mulVec, ← dotProduct_mulVec, he]
  rw [← hs, Complex.star_def, Complex.conj_re]

end QuantumCommon
