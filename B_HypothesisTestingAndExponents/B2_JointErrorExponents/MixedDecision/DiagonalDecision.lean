import PairEstimates
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

def states (p : I → H → ℝ) := fun i => diagonal (fun x => (p i x : ℂ))

def table (p : I → H → ℝ) : Prop := (∀ i x, 0 ≤ p i x) ∧ (∀ i, ∑ x, p i x = 1)

variable {p : I → H → ℝ} {w : I → ℝ}

omit [Fintype I] in
theorem states_valid (hp : table p) (i) : IsQuantumState (states p i) := by
  refine ⟨PosSemidef.diagonal (fun x => Complex.nonneg_iff.mpr ⟨hp.1 i x, rfl⟩), ?_⟩
  rw [states,trace_diagonal,← Complex.ofReal_sum,hp.2,Complex.ofReal_one]

theorem diagonal_row (hp : table p) (M : Test I H) (i) :
    error (states p) M i = ∑ x, (p i x - p i x * (M.op i x x).re) := by
  rw [Finset.sum_sub_distrib,hp.2]
  simp only [error,states,trace,diag_apply,mul_diagonal,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem column_rule (hp : table p) (M : Test I H) (w : I → ℝ) :
    weighted w (error (states p) M) = ∑ x, ((∑ i, w i * p i x) -
      ∑ i, (w i * p i x) * (M.op i x x).re) := by
  simp only [weighted,diagonal_row hp,Finset.mul_sum,mul_sub,← mul_assoc,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem diagonal_opt [Nonempty I] [DecidableEq I] (hp : table p) (hw : ∀ i, 0 ≤ w i)
    (g : H → I) (hg : ∀ x i, w i * p i x ≤ w (g x) * p (g x) x) :
    optimum (weighted w) (error (states p)) =
      ∑ x, ((∑ i, w i * p i x) - w (g x) * p (g x) x) := by
  let E := fun i => diagonal (fun x => if i = g x then (1 : ℂ) else 0)
  have ep (i) : (E i).PosSemidef := PosSemidef.diagonal (fun x => by
    split <;> simp)
  have et : ∑ i, E i = 1 := by
    ext x y
    by_cases h : x = y <;> simp [E,Matrix.sum_apply,Matrix.one_apply,h]
  let M : Test I H := ⟨E,ep,et⟩
  have : Nonempty (Test I H) := ⟨M⟩
  apply le_antisymm
  · refine (opt_le (weighted_agg hw) (error_nonneg (states_valid hp)) M).trans_eq ?_
    rw [column_rule hp]
    apply Finset.sum_congr rfl
    intro x _
    have e i : (M.op i x x).re = if i = g x then 1 else 0 := by
      simp only [M,E,diagonal_apply_eq]
      split <;> simp
    simp [e]
  apply le_ciInf
  intro N
  rw [column_rule hp]
  refine Finset.sum_le_sum fun x _ => sub_le_sub_left ?_ _
  have t : (∑ i, (N.op i x x).re) = 1 := by
    simpa [Matrix.sum_apply, Complex.re_sum] using congrArg (fun A : Mat H => (A x x).re) N.total
  calc
    _ ≤ ∑ i, w (g x) * p (g x) x * (N.op i x x).re :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg x i)
        (Complex.nonneg_iff.mp (N.pos i).diag_nonneg).1
    _ = _ := by rw [← Finset.mul_sum,t,mul_one]

variable [LinearOrder I]

theorem weight_place (e : Edge I) (v : Bool → ℝ) :
    weighted w (place e v) = weighted (fun t : Bool => if t then w e.val.2 else w e.val.1) v := by
  have eq : place e v = Pi.single e.val.1 (v false) + Pi.single e.val.2 (v true) := by
    funext i
    simp only [place, LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.single_apply]
    by_cases h : i = e.val.1
    · simp [h,e.property.ne]
    · simp [h]
  rw [eq]
  simp [weighted,mul_add, Finset.sum_add_distrib,Pi.single_apply,add_comm]

theorem diagonal_edge (hp : table p) (hw : ∀ i, 0 ≤ w i) (e : Edge I) :
    optimum (weighted w) (edgeError (states p) e) =
      ∑ x, min (w e.val.1 * p e.val.1 x) (w e.val.2 * p e.val.2 x) := by
  let a := fun t : Bool => if t then e.val.2 else e.val.1
  let v := w ∘ a
  let f := p ∘ a
  have hf : table f := ⟨fun i => hp.1 (a i), fun i => hp.2 (a i)⟩
  have hv (i) : 0 ≤ v i := hw _
  let g := fun x => decide (v false * f false x ≤ v true * f true x)
  have hg (x i) : v i * f i x ≤ v (g x) * f (g x) x := by
    by_cases h : v false * f false x ≤ v true * f true x
    · cases i <;> simp [g,h]
    · cases i <;> simp [g,h,(le_of_not_ge h)]
  have ht : binary (states p) e = states f := by funext i; cases i <;> rfl
  have hs : optimum (weighted w) (edgeError (states p) e) =
      optimum (weighted v) (error (states f)) := by
    unfold optimum
    refine iInf_congr fun M => ?_
    rw [edgeError, Function.comp_apply, weight_place, ht]
    congr 1
    funext t
    cases t <;> rfl
  rw [hs, diagonal_opt hf hv g hg]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = min (v false * f false x) (v true * f true x)
  rw [Fintype.sum_bool]
  by_cases h : v false * f false x ≤ v true * f true x
  · simp [g,h]
  · simp [g,h,min_eq_right (le_of_not_ge h)]

end MultipleDecisions
