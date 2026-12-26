import TraceTransport

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

theorem unit_spectrum {I : Type} [Fintype I] [DecidableEq I] {H : Sq I}
    (pd : H.PosSemidef) :
    ∃ (P : I → Sq I) (x : I → ℝ), ProjectionFamily P ∧
      (∀ i, (P i).trace.re = 1) ∧ (∀ i, 0 ≤ x i) ∧ binEval P x = H := by
  let U : Sq I := pd.1.eigenvectorUnitary
  have l : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have r : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  let x := pd.1.eigenvalues
  have e : H = U * diagonal (fun i => (x i : ℂ)) * Uᴴ := pd.1.spectral_theorem
  refine ⟨fun i => U * Matrix.single i i (1:ℂ) * Uᴴ, x, ⟨?_,?_,?_,?_⟩,?_,pd.eigenvalues_nonneg,?_⟩
  · intro i
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      conjTranspose_single,star_one,Matrix.mul_assoc]
  · intro i
    rw [atAngle_rotate U l,single_mul_single_same,one_mul]
  · intro i j ne
    rw [atAngle_rotate U l,single_mul_single_of_ne _ _ _ _ ne,
      Matrix.mul_zero,Matrix.zero_mul]
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,Matrix.sum_single_one,Matrix.mul_one,r]
  · intro i
    rw [Matrix.trace_mul_cycle,l,Matrix.one_mul,trace_single_eq_same,Complex.one_re]
  · rw [e,← Matrix.sum_single_eq_diagonal,Matrix.mul_sum,Matrix.sum_mul,binEval]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← Complex.coe_smul,Matrix.smul_single,
      smul_eq_mul,mul_one]

theorem regular_read {I F D J : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype D] [Fintype J] {A : D → Sq I} {H : Sq F}
    {a m : D → ℝ} {W : J → Matrix I F ℂ} {s : ℝ}
    (hu : s < 1) (ne : s ≠ 0) (hm : ∀ i, 0 < m i) (ha : ∀ i, 0 ≤ a i)
    (r : ProjectionFamily A) (rt : ∀ i, (A i).trace.re = 1) (pd : H.PosSemidef)
    (hw : ∑ j, (W j)ᴴ * W j = 1) (wm : ∑ j, W j * (W j)ᴴ = binEval A m)
    (inter : ∀ j, W j * H = binEval A (fun i => (m i)^(s-1)*a i) * W j) :
    Signed s (momentSize a s) ((binEval A (fun i => (m i)^s*a i)).trace.re) := by
  obtain ⟨P,x,p,pt,hx,eq⟩ := unit_spectrum pd
  rw [← eq] at inter
  have e := eval_mass r p rt pt hw wm inter (fun t => t)
  have l (i : D) : ((m i)^(s-1)*a i)*m i = (m i)^s*a i := by
    have := hm i
    rw [rpow_sub_one this.ne']
    field_simp
  simp only [l] at e
  rw [regular_transport hu hm ha r p rt pt hw wm inter,eval_unit_trace rt,← e]
  exact source_read hx hu ne

end RegularBridge
#print axioms RegularBridge.unit_spectrum
#print axioms RegularBridge.regular_read
