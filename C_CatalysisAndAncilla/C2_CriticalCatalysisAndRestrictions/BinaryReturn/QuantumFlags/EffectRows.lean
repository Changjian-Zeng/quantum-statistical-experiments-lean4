import QuantumFlags.PairStates
import QuantumFlags.FiniteTest

/-! Scalar constraints on all finite qubit measurements, with optional
deletion of zero outcomes before forming the two likelihoods. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Classical
variable {I : Type*}

def effectU (E : I → Matrix (Fin 2) (Fin 2) ℂ) (i : I) : ℝ := (E i 0 0).re
def effectV (E : I → Matrix (Fin 2) (Fin 2) ℂ) (i : I) : ℝ := (E i 1 1).re
def effectR (E : I → Matrix (Fin 2) (Fin 2) ℂ) (i : I) : ℝ := (E i 0 1).re

private theorem re_square {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.PosSemidef) :
    (A 0 1).re ^ 2 ≤ (A 0 0).re * (A 1 1).re := by
  have e := (Complex.nonneg_iff.mp h.det_nonneg).1
  have hz : (A 0 0).im = 0 := (Complex.nonneg_iff.mp h.diag_nonneg).2.symm
  rw [Matrix.det_fin_two, ← h.isHermitian.apply 1 0] at e
  simp only [Complex.sub_re, Complex.mul_re, hz, RCLike.star_def,
    Complex.conj_re, Complex.conj_im] at e
  nlinarith [sq_nonneg (A 0 1).im]

private theorem re_pair (a b d : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.PosSemidef) :
    (trace (symQubit a b d * A)).re =
      a * (A 0 0).re + 2 * b * (A 0 1).re + d * (A 1 1).re := by
  simp [symQubit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    ← h.isHermitian.apply 1 0, RCLike.star_def, Complex.mul_re]
  ring

variable [Fintype I]

private theorem sum_entry (E : I → Matrix (Fin 2) (Fin 2) ℂ) (hs : ∑ i, E i = 1)
    (j k : Fin 2) : (∑ i, (E i j k).re) = if j = k then 1 else 0 := by
  rw [← Complex.re_sum, ← Matrix.sum_apply, hs, Matrix.one_apply]
  split <;> simp

theorem effect_rows (E : I → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0) (hs : ∑ i, E i = 1) :
    (∀ i, 0 ≤ effectU E i) ∧ (∀ i, 0 ≤ effectV E i) ∧
    (∀ i, 0 < effectU E i + effectV E i) ∧
    (∀ i, (effectR E i)^2 ≤ effectU E i * effectV E i) ∧
    (∑ i, effectU E i) = 1 ∧ (∑ i, effectV E i) = 1 ∧ (∑ i, effectR E i) = 0 ∧
    (∀ i, (trace (rho * E i)).re = 2/3*effectU E i + 2*w*effectR E i + 1/3*effectV E i) ∧
    (∀ i, (trace (sigma * E i)).re = 1/3*effectU E i + 2*c*effectR E i + 2/3*effectV E i) := by
  refine ⟨fun i => (Complex.nonneg_iff.mp (hp i).diag_nonneg).1,
    fun i => (Complex.nonneg_iff.mp (hp i).diag_nonneg).1, ?_,
    fun i => re_square (hp i), ?_, ?_, ?_, fun i => re_pair _ _ _ (hp i),
    fun i => re_pair _ _ _ (hp i)⟩
  · intro i
    have u : 0 < (E i).trace := lt_of_le_of_ne (hp i).trace_nonneg
      (Ne.symm (mt (hp i).trace_eq_zero_iff.mp (hn i)))
    simpa [trace, diag, Fin.sum_univ_two, effectU, effectV] using (Complex.pos_iff.mp u).1
  · simpa [effectU] using sum_entry E hs 0 0
  · simpa [effectV] using sum_entry E hs 1 1
  · simpa [effectR] using sum_entry E hs 0 1

private theorem sum_nonzero {A B : Type*} [Zero A] [DecidableEq A] [AddCommMonoid B]
    (E : I → A) (f : A → B) (hf : f 0 = 0) :
    (∑ i : {i // E i ≠ 0}, f (E i.1)) = ∑ i, f (E i) := by
  have s := Fintype.sum_subtype_add_sum_subtype (fun i => E i ≠ 0) (fun i => f (E i))
  have e : (∑ i : {i // ¬ E i ≠ 0}, f (E i.1)) = 0 := by
    exact Finset.sum_eq_zero fun i _ => by rw [not_not.mp i.property, hf]
  rw [e, add_zero] at s
  exact s

theorem zero_filter_general {J : Type*} [Fintype J] [DecidableEq J]
    (E : I → Matrix J J ℂ) (hs : ∑ i, E i = 1) (R S : Matrix J J ℂ) :
    (∑ i : {i // E i ≠ 0}, E i.1) = 1 ∧
    entropy (fun i : {i // E i ≠ 0} => (trace (R * E i.1)).re)
      (fun i => (trace (S * E i.1)).re) =
    entropy (fun i => (trace (R * E i)).re) (fun i => (trace (S * E i)).re) := by
  refine ⟨(sum_nonzero E id rfl).trans hs, ?_⟩
  exact sum_nonzero E (fun A => (trace (R * A)).re *
    Real.log ((trace (R * A)).re / (trace (S * A)).re)) (by simp)

theorem zero_filter (E : I → Matrix (Fin 2) (Fin 2) ℂ) (hs : ∑ i, E i = 1) :
    (∑ i : {i // E i ≠ 0}, E i.1) = 1 ∧
    entropy (fun i : {i // E i ≠ 0} => (trace (rho * E i.1)).re)
      (fun i => (trace (sigma * E i.1)).re) =
    entropy (fun i => (trace (rho * E i)).re) (fun i => (trace (sigma * E i)).re) :=
  zero_filter_general E hs rho sigma

end QuantumFlags
