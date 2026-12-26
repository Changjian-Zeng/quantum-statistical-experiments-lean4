import RayBound
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable {A : Sq X.D} {a t : ℝ}

def Branch.stretch (u : Branch X) (ht : 0 ≤ t) : Branch X where
  Y := u.Y
  U := Real.sqrt t • u.U
  s := fun i => t * u.s i
  nn := fun i => mul_nonneg ht (u.nn i)
  le := fun i => by
    rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      Real.mul_self_sqrt ht,← smul_smul]
    exact smul_le_smul_of_nonneg_left (u.le i) ht

omit [Fintype L] in
theorem Branch.stretch_gram (u : Branch X) (ht : 0 ≤ t) :
    (u.stretch ht).gram = t • u.gram := by
  change (Real.sqrt t • u.U)ᴴ * (Real.sqrt t • u.U) = t • (u.Uᴴ * u.U)
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ht]

theorem Branch.stretch_val (h : Ordinary c g) (u : Branch X) (ht : 0 < t) :
    (u.stretch ht.le).val c g = t * u.val c g := by
  have e : weightFactor c (fun i => t * u.s i) = weightFactor c (fun _ => t) * weightFactor c u.s := by
    unfold weightFactor
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_rpow ht.le (u.nn i)
  simp only [val,stretch,e,weight_const h.degree ht,mul_assoc]

theorem Bound.scale (h : Ordinary c g) (ht : 0 ≤ t) (p : Bound c g X A a) :
    Bound c g X (t • A) (t*a) := by
  rcases ht.eq_or_lt with rfl|pos
  · simpa using Bound.zero c g X
  obtain ⟨I,fi,f,u,v⟩ := p
  refine ⟨I,fi,fun i => (f i).stretch ht,?_,?_⟩
  · simp only [Branch.stretch_gram,← Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left u ht
  · simp only [Branch.stretch_val h _ pos,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left v ht

def Branch.pull (u : Branch Y) (V : Matrix Y.D X.D ℂ) (hv : ∀ i, V * X.val i * Vᴴ ≤ Y.val i) :
    Branch X where
  Y := u.Y
  U := u.U * V
  s := u.s
  nn := u.nn
  le := fun i => by
    have l := (Matrix.le_iff.mp (hv i)).mul_mul_conjTranspose_same u.U
    rw [Matrix.mul_sub,Matrix.sub_mul] at l
    simpa only [Matrix.mul_assoc,conjTranspose_mul] using (Matrix.le_iff.mpr l).trans (u.le i)

theorem Bound.pull {B : Sq Y.D} (p : Bound c g Y B a) (V : Matrix Y.D X.D ℂ)
    (hv : ∀ i, V * X.val i * Vᴴ ≤ Y.val i) :
    Bound c g X (Vᴴ * B * V) a := by
  obtain ⟨I,fi,f,u,v⟩ := p
  refine ⟨I,fi,fun i => (f i).pull V hv,?_,v⟩
  have l := (Matrix.le_iff.mp u).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul] at l
  change Vᴴ * B * V ≤ ∑ i, ((f i).U * V)ᴴ * ((f i).U * V)
  simpa only [Branch.gram, conjTranspose_mul, Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_assoc] using Matrix.le_iff.mpr l

end RayForms
#print axioms RayForms.Branch.stretch
#print axioms RayForms.Branch.stretch_gram
#print axioms RayForms.Branch.stretch_val
#print axioms RayForms.Bound.scale
#print axioms RayForms.Branch.pull
#print axioms RayForms.Bound.pull
