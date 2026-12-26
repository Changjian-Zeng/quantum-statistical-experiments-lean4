import BlockDiagMemory.Basic

noncomputable section
namespace MeasuredRadius
open Matrix Real BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1000000

def point (l t p q : ℝ) := sqrt (p*q) * exp (-l* |t-log (p/q)|)

theorem point_nonneg (l t p q : ℝ) : 0 ≤ point l t p q := by
  unfold point
  positivity

theorem point_zero_left (l t q : ℝ) : point l t 0 q = 0 := by simp [point]
theorem point_zero_right (l t p : ℝ) : point l t p 0 = 0 := by simp [point]

structure Test (I : Type) [DecidableEq I] where
  Event : Type
  [finite : Fintype Event]
  effect : Event → Matrix I I ℂ
  positive : ∀ j, (effect j).PosSemidef
  complete : ∑ j, effect j = 1

attribute [instance] Test.finite

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {P Q : Matrix I I ℂ}

instance : Nonempty (Test I) :=
  ⟨{ Event := Unit
     effect := fun _ => 1
     positive := fun _ => PosSemidef.one
     complete := by simp }⟩

def Test.read (M : Test I) (P : Matrix I I ℂ) (j : M.Event) := (P*M.effect j).trace.re

theorem Test.real (M : Test I) (hp : P.PosSemidef) (j : M.Event) :
    (P*M.effect j).trace = (M.read P j : ℂ) ∧ 0 ≤ M.read P j := by
  let A := CFC.sqrt (M.effect j)
  have e : A*A = M.effect j := CFC.sqrt_mul_sqrt_self _ (M.positive j).nonneg
  have h : Aᴴ = A := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have z : (P*M.effect j).trace = (Aᴴ*P*A).trace := by
    rw [h,Matrix.trace_mul_comm (A*P),← Matrix.mul_assoc,e,Matrix.trace_mul_comm]
  have pd := hp.conjTranspose_mul_mul_same A
  unfold read
  rw [z]
  exact ⟨Complex.ext rfl (posSemidef_trace_im_zero pd),posSemidef_trace_re_nonneg pd⟩

theorem Test.total (M : Test I) (hp : IsQuantumState P) : ∑ j, M.read P j = 1 := by
  rw [show (∑ j, M.read P j) = (P * ∑ j, M.effect j).trace.re by
    rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]; rfl,
    M.complete,Matrix.mul_one,hp.2,Complex.one_re]

def score (l t : ℝ) (P Q : Matrix I I ℂ) (M : Test I) :=
  ∑ j, point l t (M.read P j) (M.read Q j)

def G (l t : ℝ) (P Q : Matrix I I ℂ) := ⨅ M : Test I, score l t P Q M

theorem score_nonneg (l t : ℝ) (P Q : Matrix I I ℂ) (M : Test I) :
    0 ≤ score l t P Q M :=
  Finset.sum_nonneg fun _ _ => point_nonneg _ _ _ _

theorem G_le_score (l t : ℝ) (P Q : Matrix I I ℂ) (M : Test I) :
    G l t P Q ≤ score l t P Q M :=
  ciInf_le ⟨0,by rintro _ ⟨N,rfl⟩; exact score_nonneg _ _ _ _ _⟩ M

theorem G_nonneg (l t : ℝ) (P Q : Matrix I I ℂ) : 0 ≤ G l t P Q :=
  le_ciInf (score_nonneg l t P Q)

def Test.pull (M : Test O) (Φ : CPTPMap I O) : Test I where
  Event := M.Event
  effect := fun j => ∑ r, (Φ.kraus r)ᴴ * M.effect j * Φ.kraus r
  positive := fun j => Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun r _ =>
    ((M.positive j).conjTranspose_mul_mul_same (Φ.kraus r)).nonneg)
  complete := by
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul,← Matrix.mul_sum,M.complete,Matrix.mul_one,Φ.trace_preserving]

theorem Test.pull_read (M : Test O) (Φ : CPTPMap I O) (P : Matrix I I ℂ) (j : M.Event) :
    (M.pull Φ).read P j = M.read (Φ.apply P) j := by
  change (P * (∑ r, (Φ.kraus r)ᴴ * M.effect j * Φ.kraus r)).trace.re =
    ((∑ r, Φ.kraus r * P * (Φ.kraus r)ᴴ) * M.effect j).trace.re
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.trace_mul_cycle' P ((Φ.kraus r)ᴴ * M.effect j) (Φ.kraus r)]
  simp only [Matrix.mul_assoc]

theorem G_mono (l t : ℝ) (Φ : CPTPMap I O) (P Q : Matrix I I ℂ) :
    G l t P Q ≤ G l t (Φ.apply P) (Φ.apply Q) := by
  refine le_ciInf fun M => (G_le_score l t P Q (M.pull Φ)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ =>
    congrArg₂ (point l t) (M.pull_read Φ P j) (M.pull_read Φ Q j)

end MeasuredRadius

#print axioms MeasuredRadius.point
#print axioms MeasuredRadius.point_nonneg
#print axioms MeasuredRadius.point_zero_left
#print axioms MeasuredRadius.point_zero_right
#print axioms MeasuredRadius.Test
#print axioms MeasuredRadius.Test.read
#print axioms MeasuredRadius.Test.real
#print axioms MeasuredRadius.Test.total
#print axioms MeasuredRadius.score
#print axioms MeasuredRadius.G
#print axioms MeasuredRadius.score_nonneg
#print axioms MeasuredRadius.G_le_score
#print axioms MeasuredRadius.G_nonneg
#print axioms MeasuredRadius.Test.pull
#print axioms MeasuredRadius.Test.pull_read
#print axioms MeasuredRadius.G_mono
