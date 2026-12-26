import SpectralReturn.Core
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

noncomputable section
namespace SpectralReturn
open Real Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem has_spec {X : Matrix I I ℂ} (h : IsQuantumState X) : ∃ a : Spec I, a.op = X := by
  let H := h.1.isHermitian
  refine ⟨⟨H.eigenvectorUnitary,H.eigenvectorUnitary.property.1,H.eigenvectorUnitary.property.2,
    H.eigenvalues,h.1.eigenvalues_nonneg⟩,?_⟩
  exact H.spectral_theorem.symm

theorem Spec.positive (a : Spec I) : a.op.PosSemidef := by
  refine PosSemidef.mul_mul_conjTranspose_same ?_ a.U
  rw [posSemidef_diagonal_iff]
  intro i
  exact_mod_cast a.nn i

theorem Spec.sqrt_op (a : Spec I) :
    CFC.sqrt a.op = a.U * diagonal (fun i => ((√(a.val i)):ℂ)) * a.Uᴴ := by
  have ps : (a.U * diagonal (fun i => ((√(a.val i)):ℂ)) * a.Uᴴ).PosSemidef := by
    refine PosSemidef.mul_mul_conjTranspose_same ?_ a.U
    rw [posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sqrt_nonneg (a.val i)
  apply (CFC.sqrt_eq_iff _ _ a.positive.nonneg ps.nonneg).mpr
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc a.Uᴴ a.U,a.left,Matrix.one_mul,← Matrix.mul_assoc (diagonal _)
    (diagonal _),diagonal_mul_diagonal]
  have e (i : I) : ((√(a.val i)):ℂ) * ((√(a.val i)):ℂ) = (a.val i : ℂ) := by
    norm_cast
    exact mul_self_sqrt (a.nn i)
  simp only [e,op,Matrix.mul_assoc]

theorem Spec.total (a : Spec I) (ha : IsQuantumState a.op) : ∑ i, a.val i = 1 := by
  have e := ha.2
  rw [Spec.op,trace_mul_comm,← Matrix.mul_assoc,a.left,Matrix.one_mul,trace_diagonal] at e
  exact_mod_cast e

theorem weighted_trace (a b : Spec I) (V : Matrix I I ℂ) :
    (CFC.sqrt a.op * CFC.sqrt b.op * V).trace.re =
      ∑ i, ∑ j, √(a.val i) * √(b.val j) *
        ((a.Uᴴ * b.U) i j * (b.Uᴴ * V * a.U) j i).re := by
  rw [a.sqrt_op,b.sqrt_op]
  have e : ((a.U * diagonal (fun i => ((√(a.val i)):ℂ)) * a.Uᴴ) *
      (b.U * diagonal (fun j => ((√(b.val j)):ℂ)) * b.Uᴴ) * V).trace =
      ((diagonal (fun i => ((√(a.val i)):ℂ)) * (a.Uᴴ * b.U) *
      diagonal (fun j => ((√(b.val j)):ℂ))) * (b.Uᴴ * V * a.U)).trace := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm a.U]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.trace,Matrix.diag,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,diagonal_mul]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem affinity (a b : Spec I) : mass a b = (CFC.sqrt a.op * CFC.sqrt b.op).trace.re := by
  rw [← Matrix.mul_one (CFC.sqrt a.op * CFC.sqrt b.op),weighted_trace,Matrix.mul_one,
    show b.Uᴴ * a.U = (a.Uᴴ * b.U)ᴴ by simp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,RCLike.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]
  rfl

theorem root_eq_of_commute (a b : Spec I) (h : Commute a.op b.op) :
    rootFidelity a.op b.op = mass a b := by
  have h₁ : Commute (CFC.sqrt a.op) b.op := h.cfcₙ_nnreal NNReal.sqrt
  have h₂ : Commute (CFC.sqrt a.op) (CFC.sqrt b.op) :=
    (h₁.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hp := h₂.mul_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)
  have e : CFC.sqrt (CFC.sqrt a.op * b.op * CFC.sqrt a.op) =
      CFC.sqrt a.op * CFC.sqrt b.op := by
    have herm : (CFC.sqrt a.op)ᴴ = CFC.sqrt a.op :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have ps := (b.positive.mul_mul_conjTranspose_same (CFC.sqrt a.op)).nonneg
    rw [herm] at ps
    apply (CFC.sqrt_eq_iff _ _ ps hp).mpr
    rw [h₂.eq,← Matrix.mul_assoc,← h₂.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt b.op) (CFC.sqrt b.op),
      CFC.sqrt_mul_sqrt_self b.op b.positive.nonneg]
  rw [rootFidelity,e,affinity]

end SpectralReturn
