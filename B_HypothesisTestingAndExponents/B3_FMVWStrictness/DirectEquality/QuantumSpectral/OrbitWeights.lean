import QuantumSpectral.OrbitTest
import Mathlib.Analysis.Convex.Combination

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem sample_expansion {F : Finset (Space (m^n))}
    (hs : ↑F ⊆ unitaryPowers m n)
    {P : Mat (Fin (m^n) × Fin (m^n))}
    (hp : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) ''
       (F : Set (Space (m^n))))) :
    ∃ (s : Finset ↥F) (U : ↥F → Matrix.unitaryGroup (Fin m) ℂ) (w : ↥F → ℝ),
      (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i = 1 ∧
      ∀ v : Fin (m^n) × Fin (m^n) → ℂ,
        (star v ⬝ᵥ P *ᵥ v).re =
          ∑ i ∈ s, w i * ‖star v ⬝ᵥ flat (matTensorPow (U i).val n)‖^2 := by
  classical
  let A := fun i : ↥F => vecMulVec (flat i.val) (star (flat i.val))
  have h : P ∈ convexHull ℝ (Set.range A) := by
    refine convexHull_mono ?_ hp
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,hw1,he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at he
  have un (i : ↥F) : ∃ U : Matrix.unitaryGroup (Fin m) ℂ,
      matTensorPow U.val n = i.val := hs i.property
  choose U hu using un
  let t := s.filter (fun i => w i ≠ 0)
  have tw : ∀ i ∈ s, i ∉ t → w i = 0 := by
    intro i hi e
    by_contra hn
    exact e (Finset.mem_filter.mpr ⟨hi,hn⟩)
  refine ⟨t,U,w,?_,(Finset.sum_subset (Finset.filter_subset _ _) tw).trans hw1,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (hw i a) b.symm
  intro v
  rw [← he]
  have lin (B : Mat (Fin (m^n) × Fin (m^n))) :
      star v ⬝ᵥ B *ᵥ v = (B * vecMulVec v (star v)).trace := by
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rw [lin,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  symm
  refine (Finset.sum_subset (s₁ := t) (s₂ := s) (Finset.filter_subset _ _)
    (f := fun i => w i * ‖star v ⬝ᵥ flat (matTensorPow (U i).val n)‖^2)
    (fun i hi e => by rw [tw i hi e,zero_mul])).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [hu i,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,← lin]
  have key : A i *ᵥ v = (star (flat i.val) ⬝ᵥ v) • flat i.val := by
    unfold A
    rw [vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  rw [key,dotProduct_smul,smul_eq_mul,star_dotProduct (flat i.val),Complex.star_def,
    Complex.mul_re,Complex.conj_im,Complex.conj_re,neg_mul,sub_neg_eq_add,
    ← Complex.normSq_apply,Complex.normSq_eq_norm_sq]

end QuantumSpectral
