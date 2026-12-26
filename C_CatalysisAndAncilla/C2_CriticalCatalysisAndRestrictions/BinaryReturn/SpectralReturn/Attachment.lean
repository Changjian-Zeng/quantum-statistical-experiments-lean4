import SpectralReturn.Level
import SpectralReturn.Factors
import SpectralReturn.Obstruction

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {C D : Step} {J q : ℝ}

theorem Chart.value {a b : Spec I} (c : Chart a b C q J) :
    -log (CFC.sqrt a.op * CFC.sqrt b.op).trace.re = J := by
  have h := c (fun _ => 1)
  simp only [eval,mul_one,C.total] at h
  rw [← affinity,mass,h,log_exp,neg_neg]

def rows (e : ℕ) (q : ℝ) (i : Fin 2) := (factors e q i).op

theorem row_state (e : ℕ) (q : ℝ) (i : Fin 2) : IsQuantumState (rows e q i) :=
  (factors_state e q i).isQuantumState

theorem row_positive (e : ℕ) (q : ℝ) (i j : Fin 2) :
    0 < (rows e q i * rows e q j).trace.re :=
  by
    let f := (Fintype.equivFin (Space e)).symm
    have t (i : Fin 2) : IsFaithfulState ((rows e q i).submatrix f f) :=
      ⟨(factors_state e q i).1.submatrix f.injective,
        (f.sum_comp (fun j => rows e q i j j)).trans (row_state e q i).2⟩
    have h := faithful_overlap (t i) (t j).isQuantumState
    rwa [submatrix_mul_equiv,CommonReturn.trace_group] at h

theorem row_cost (e : ℕ) (q : ℝ) :
    -log (CFC.sqrt (rows e q 0) * CFC.sqrt (rows e q 1)).trace.re = cost e q :=
  (factors_chart e q).value

def attach (C : Step) (e : ℕ) (q : ℝ) (i : Fin 2) := C.diagonal i ⊗ₖ rows e q i

theorem full (C : Step) (e : ℕ) (q : ℝ) (i : Fin 2) :
    IsFaithfulState (attach C e q i) := by
  refine ⟨(CommonReturn.Cycle.faithful C i).1.kronecker (factors_state e q i).1,?_⟩
  rw [attach,trace_kronecker,(C.diagonal_state i).2,(row_state e q i).2,one_mul]

theorem noncommuting (C : Step) (e : ℕ) (hq : 0 < q) :
    ¬Commute (attach C e q 0) (attach C e q 1) :=
  fun f => CommonReturn.preserve_noncommuting (T:=rows e q) (factors_ne e hq) C f.eq

def spread (e : ℕ) (q : ℝ) := q^2 * (profile e q).variance 0

theorem model (e M : ℕ) (hM : 0 < M) (h : C.G (1/2) = J) :
    let s := 1/(M:ℝ)
    Model (attach C e s) (grid C (profile e s) M 1 (Or.inr rfl)) s (J+cost e s) := by
  intro s
  refine ⟨(diagSpec C 0).join (factors e s 0), (diagSpec C 1).join (factors e s 1),
    by rw [Spec.join_op,diag_op]; rfl,by rw [Spec.join_op,diag_op]; rfl,?_⟩
  apply Chart.join
  · rw [show s * (M:ℝ) = 1 by unfold s; field_simp]
    exact diag_chart h
  simpa using factors_chart e s

theorem attached_barrier (h : Contact C D J) (e M : ℕ) (hM : 0 < M) (d : ℕ) :
    let s := 1/(M:ℝ)
    let u := C.variance 0 + spread e s
    let v := D.variance 0 + spread e s
    ∀ a : ℝ, 0 < a → a < threshold u v (J+cost e s) d →
      barrier (attach C e s) (attach D e s) d a := by
  intro s u v a ha small
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < u := add_pos (C.variance_pos _) (mul_pos (sq_pos_of_pos hs)
    ((profile e s).variance_pos 0))
  have hv : u < v := add_lt_add_left h.spread _
  apply obstruction (model e M hM h.left) (model e M hM h.right) hs d ha
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (1/(M:ℝ)))
    rw [scaled_grid _ _ _ hM,scaled_grid _ _ _ hM]
    exact hv
  rw [scaled_grid _ _ _ hM,scaled_grid _ _ _ hM]
  exact threshold_test hu hv ha small

end SpectralReturn
