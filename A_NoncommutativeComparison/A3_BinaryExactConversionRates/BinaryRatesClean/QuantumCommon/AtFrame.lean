import QuantumCommon.AtMatch
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D]

def atFrame (s : D → ℝ) (i : Fin 2) : Matrix (D × Fin 2) D ℂ :=
  Matrix.of fun p g => if p.1 = g then jdGramRays (s g) i p.2 else 0

def atVec (s : D → ℝ) (i : Fin 2) (g : D) : D × Fin 2 → ℂ :=
  fun x => atFrame s i x g

theorem atFrame_dot (s : D → ℝ) (hs : ∀ g, 0 ≤ s g) (hu : ∀ g, s g ≤ 1)
    (i j : Fin 2) (x y : D) :
    star (atVec s i x) ⬝ᵥ atVec s j y =
    if x = y then (if i = j then 1 else (s x:ℂ)) else 0 := by
  have h := jdGram_overlap (hs x) (hu x) i j
  rw [dotProduct,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · by_cases hxy : x = y
    · subst y
      by_cases hij : i = j <;> simpa [atVec,atFrame,dotProduct,hij] using h
    · simp [atVec,atFrame,hxy]
  · intro z hz
    simp [atVec,atFrame,hz]

theorem atFrame_iso (s : D → ℝ) (hs : ∀ g, 0 ≤ s g) (hu : ∀ g, s g ≤ 1)
    (i : Fin 2) : (atFrame s i)ᴴ * atFrame s i = 1 := by
  ext x y : 1
  rw [Matrix.one_apply]
  simpa [atVec,Matrix.mul_apply,dotProduct] using atFrame_dot s hs hu i i x y

theorem atFrame_cross (s : D → ℝ) (hs : ∀ g, 0 ≤ s g) (hu : ∀ g, s g ≤ 1) :
    (atFrame s 0)ᴴ * atFrame s 1 = diagonal (fun g => (s g:ℂ)) := by
  ext x y : 1
  rw [diagonal_apply]
  simpa [atVec,Matrix.mul_apply,dotProduct] using atFrame_dot s hs hu 0 1 x y


def atMix (s p : D → ℝ) (i : Fin 2) : Sq (D × Fin 2) :=
  atFrame s i * diagonal (fun x => (p x:ℂ)) * (atFrame s i)ᴴ

theorem atMix_sum (s p : D → ℝ) (i : Fin 2) :
    atMix s p i = ∑ g, (p g:ℂ) • vecProj (atVec s i g) := by
  ext x y : 1
  simp only [atMix,Matrix.sum_apply,Matrix.smul_apply,vecProj_apply,atVec,
    Matrix.mul_apply,diagonal_apply,conjTranspose_apply,smul_eq_mul]
  simp [mul_ite]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem atMix_state (s p : D → ℝ) (hs : ∀ g, 0 ≤ s g) (hu : ∀ g, s g ≤ 1)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (i : Fin 2) :
    IsQuantumState (atMix s p i) := by
  have hh : IsQuantumState (diagonal (fun x => (p x:ℂ))) := by
    constructor
    · rw [posSemidef_diagonal_iff]
      intro x
      exact_mod_cast hp x
    · simp [trace, ← Complex.ofReal_sum, ht]
  exact fcEmbed_state (V := atFrame s i) (atFrame_iso s hs hu i) hh

end QuantumCommon
