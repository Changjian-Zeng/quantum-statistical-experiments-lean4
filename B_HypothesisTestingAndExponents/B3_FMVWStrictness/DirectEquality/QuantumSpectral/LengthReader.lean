import QuantumSpectral.Reading

/-! Trace norm of a Hermitian difference and a test attaining half of it. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

/-- Full (not halved) trace norm on Hermitian differences. -/
def traceLength (A B : Space m) : ℝ := by
  classical
  exact if h : (A-B).IsHermitian then ∑ i, |h.eigenvalues i| else 0

theorem traceLength_nonneg (A B : Space m) : 0 ≤ traceLength A B := by
  unfold traceLength
  split
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

theorem traceLength_reader (ha : A ∈ flatStates m) (hb : B ∈ flatStates m) :
    ∃ P : Space m, 0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧
      (P * (A-B)).trace.re = traceLength A B / 2 := by
  let h := ha.1.isHermitian.sub hb.1.isHermitian
  let U : Space m := h.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  let e := h.eigenvalues
  let c (i : Fin m) : ℝ := if 0 ≤ e i then 1 else 0
  let D (v : Fin m → ℝ) : Space m := diagonal (fun i => (v i : ℂ))
  let F (v : Fin m → ℝ) := U * D v * Uᴴ
  have ps (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ F v := by
    have hp : (D v).PosSemidef :=
      PosSemidef.diagonal (fun i => Complex.real_le_real.mpr (hv i))
    exact (hp.mul_mul_conjTranspose_same U).nonneg
  have product (v w : Fin m → ℝ) : F v * F w = F (fun i => v i * w i) := by
    unfold F D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hl,
      Matrix.mul_one,Matrix.mul_assoc U,diagonal_mul_diagonal]
    simp only [Complex.ofReal_mul]
  have tr (v : Fin m → ℝ) : (F v).trace.re = ∑ i, v i := by
    unfold F D
    rw [trace_mul_comm,← Matrix.mul_assoc,hl,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp
  have he : A - B = F e := h.spectral_theorem
  have tz : (∑ i, e i) = 0 := by
    rw [← tr,← he,trace_sub,ha.2,hb.2,sub_self,Complex.zero_re]
  refine ⟨F c,ps c (by intro i; unfold c; split <;> simp),?_,?_,?_⟩
  · apply sub_nonneg.mp
    have t : 1 - F c = F (fun i => 1 - c i) := by
      have hd : D (fun i => 1 - c i) = 1 - D c := by
        unfold D
        rw [← diagonal_one,diagonal_sub]
        simp
      unfold F
      rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,hu]
    rw [t]
    apply ps
    intro i
    unfold c
    split <;> simp
  · rw [product]
    apply congrArg F
    funext i
    unfold c
    split <;> simp
  · rw [he,product,tr,traceLength,dite_eq_left h]
    change (∑ i, c i * e i) = (∑ i, |e i|) / 2
    calc
      _ = ∑ i, (|e i| + e i) / 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases g : 0 ≤ e i
        · simp only [c,ite_eq_left g,abs_of_nonneg g]; ring
        · simp only [c,ite_eq_right g,abs_of_neg (lt_of_not_ge g)]; ring
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,tz,add_zero]

end QuantumSpectral
