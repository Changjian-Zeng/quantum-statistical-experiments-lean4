import MeasurementPoint
import MeasurementFidelity

noncomputable section
namespace MeasuredRadius
open Matrix Real BlockDiagMemory QuantumFlags
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] {P Q : Matrix J J ℂ}
  {l : ℝ} {p q : I → ℝ} {u v : O → ℝ}

def Test.restrict (M : Test (I × J)) (i : I) : Test J where
  Event := M.Event
  effect := fun j => (M.effect j).submatrix (Prod.mk i) (Prod.mk i)
  positive := fun j => (M.positive j).submatrix (Prod.mk i)
  complete := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.submatrix_apply]
    rw [← Matrix.sum_apply,M.complete]
    simp [Matrix.one_apply]

theorem Test.restrict_read (M : Test (I × J)) (P : Matrix J J ℂ) (p : I → ℝ)
    (j : M.Event) :
    M.read (labelState p ⊗ₖ P) j = ∑ i, p i * (M.restrict i).read P j := by
  have e : trace ((labelState p ⊗ₖ P)*M.effect j) =
      ∑ i, (p i : ℂ)*trace (P*(M.restrict i).effect j) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker_apply,labelState,Matrix.diagonal_apply,Test.restrict,Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro k _ h
      simp [Ne.symm h])]
    simp only [ite_true,Finset.mul_sum,mul_assoc]
  simp [Test.read,e,Complex.re_sum,Complex.mul_re]

def Test.join (N : I → Test J) : Test (I × J) where
  Event := Σ i, (N i).Event
  effect := fun z => labelPoint z.1 ⊗ₖ (N z.1).effect z.2
  positive := fun z => (point_positive z.1).kronecker ((N z.1).positive z.2)
  complete := by
    rw [Fintype.sum_sigma]
    ext ⟨i,x⟩ ⟨k,y⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,← Finset.mul_sum]
    simp only [← Matrix.sum_apply,Test.complete]
    by_cases h : i = k <;> simp [labelPoint,Matrix.one_apply,h]

theorem Test.join_read (N : I → Test J) (P : Matrix J J ℂ) (p : I → ℝ)
    (i : I) (j : (N i).Event) :
    (Test.join N).read (labelState p ⊗ₖ P) ⟨i,j⟩ = p i * (N i).read P j := by
  have e : trace (labelState p * labelPoint i) = (p i : ℂ) := by
    simp [labelState,labelPoint,trace,diag,mul_diagonal]
  change (trace ((labelState p ⊗ₖ P) * (labelPoint i ⊗ₖ (N i).effect j))).re = _
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,e]
  simp [Test.read,Complex.mul_re]

theorem join_score (l t : ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (N : I → Test J) :
    score l t (labelState p ⊗ₖ P) (labelState q ⊗ₖ Q) (Test.join N) =
      ∑ i, sqrt (p i*q i)*score l (t-log (p i/q i)) P Q (N i) := by
  change (∑ z : Σ i, (N i).Event, point l t
    ((Test.join N).read (labelState p ⊗ₖ P) z) ((Test.join N).read (labelState q ⊗ₖ Q) z)) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [score,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Test.join_read,Test.join_read,point_scale l t (hp i) (hq i)
    (((N i).real hP j).2) (((N i).real hQ j).2)]

theorem blocks_lower (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (t : ℝ) :
    (∑ i, sqrt (p i*q i)*G l (t-log (p i/q i)) P Q) ≤
      G l t (labelState p ⊗ₖ P) (labelState q ⊗ₖ Q) := by
  refine le_ciInf fun M => ?_
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
    (G_le_score l (t-log (p i/q i)) P Q (M.restrict i)) (sqrt_nonneg (p i*q i))).trans ?_
  change (∑ i, sqrt (p i*q i)*∑ j : M.Event, point l (t-log (p i/q i))
    ((M.restrict i).read P j) ((M.restrict i).read Q j)) ≤ _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,score]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [M.restrict_read,M.restrict_read]
  have h (i : I) := ((M.restrict i).real hP j).2
  have k (i : I) := ((M.restrict i).real hQ j).2
  simp_rw [← fun i => point_scale l t (hp i) (hq i) (h i) (k i)]
  exact point_sum hl hl' t (fun i => mul_nonneg (hp i).le (h i))
    (fun i => mul_nonneg (hq i).le (k i))

theorem blocks_upper (l t : ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    G l t (labelState p ⊗ₖ P) (labelState q ⊗ₖ Q) ≤
      ∑ i, sqrt (p i*q i)*G l (t-log (p i/q i)) P Q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let w := ∑ i, sqrt (p i*q i)
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => sqrt_nonneg _
  let δ := ε/(1+w)
  have hd : 0 < δ := div_pos hε (by positivity)
  have approx (i : I) : ∃ N : Test J,
      score l (t-log (p i/q i)) P Q N < G l (t-log (p i/q i)) P Q + δ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hd)
  choose N hN using approx
  refine (G_le_score _ _ _ _ (Test.join N)).trans ?_
  rw [join_score l t hp hq hP hQ]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hN i).le (sqrt_nonneg (p i*q i))).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  change w * δ ≤ ε
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ ε (show 1+w ≠ 0 by positivity))

theorem G_blocks (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (t : ℝ) :
    G l t (labelState p ⊗ₖ P) (labelState q ⊗ₖ Q) =
      ∑ i, sqrt (p i*q i)*G l (t-log (p i/q i)) P Q :=
  le_antisymm (blocks_upper l t hp hq hP hQ) (blocks_lower hl hl' hp hq hP hQ t)

/-- A common finite channel returns the same independent quantum register on
both rows. No rank assumption is imposed on either register state. -/
theorem blocks_le (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hP : IsQuantumState P) (hQ : IsQuantumState Q) (Φ : CPTPMap (I × J) (O × J))
    (e : Φ.apply (labelState p ⊗ₖ P) = labelState u ⊗ₖ P)
    (f : Φ.apply (labelState q ⊗ₖ Q) = labelState v ⊗ₖ Q) (t : ℝ) :
    (∑ i, sqrt (p i*q i)*G l (t-log (p i/q i)) P Q) ≤
      ∑ i, sqrt (u i*v i)*G l (t-log (u i/v i)) P Q := by
  rw [← G_blocks hl hl' hp hq hP.1 hQ.1,← G_blocks hl hl' hu hv hP.1 hQ.1,← e,← f]
  exact G_mono _ _ Φ _ _

end MeasuredRadius

#print axioms MeasuredRadius.Test.restrict
#print axioms MeasuredRadius.Test.restrict_read
#print axioms MeasuredRadius.Test.join
#print axioms MeasuredRadius.Test.join_read
#print axioms MeasuredRadius.join_score
#print axioms MeasuredRadius.blocks_lower
#print axioms MeasuredRadius.blocks_upper
#print axioms MeasuredRadius.G_blocks
#print axioms MeasuredRadius.blocks_le
