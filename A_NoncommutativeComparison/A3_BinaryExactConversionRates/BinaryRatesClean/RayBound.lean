import RayBase
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

structure Branch (X : Packet L) where
  Y : Packet L
  U : Matrix Y.D X.D ℂ
  s : L → ℝ
  nn : ∀ i, 0 ≤ s i
  le : ∀ i, U * X.val i * Uᴴ ≤ s i • Y.val i

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

def Branch.val (c : L → ℝ) (g : Packet L → ℝ) (a : Branch X) :=
  weightFactor c a.s * symRadius c g a.Y

def Branch.gram (a : Branch X) := a.Uᴴ * a.U

def Bound (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (A : Sq X.D) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Branch X),
    A ≤ ∑ i, (f i).gram ∧ (∑ i, (f i).val c g) ≤ b

variable {A B : Sq X.D} {a b : ℝ}

theorem Branch.nn_val (h : Ordinary c g) (u : Branch X) : 0 ≤ u.val c g :=
  mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (u.nn i) _) (sym_nonneg h _)

theorem Bound.nonneg (h : Ordinary c g) (p : Bound c g X A a) : 0 ≤ a := by
  obtain ⟨I,_,f,_,le⟩ := p
  exact (Finset.sum_nonneg fun i _ => (f i).nn_val h).trans le

theorem Bound.weaken (p : Bound c g X A a) (le : B ≤ A) (e : a ≤ b) : Bound c g X B b := by
  obtain ⟨I,fi,f,u,v⟩ := p
  exact ⟨I,fi,f,le.trans u,v.trans e⟩

theorem Bound.unit (h : Ordinary c g) (X : Packet L) : Bound c g X 1 (symRadius c g X) := by
  let u : Branch X := ⟨X,1,fun _ => 1,fun _ => zero_le_one,fun _ => by simp⟩
  exact ⟨Unit,inferInstance,fun _ => u, by simp [Branch.gram,u],
    by simp [Branch.val,u,weight_const h.degree one_pos]⟩

theorem Bound.single (c : L → ℝ) (g : Packet L → ℝ) (u : Branch X) :
    Bound c g X u.gram (u.val c g) :=
  ⟨Unit,inferInstance,fun _ => u,by simp,by simp⟩

theorem Bound.zero (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) : Bound c g X 0 0 :=
  ⟨Empty,inferInstance,Empty.elim,by simp,by simp⟩

theorem Bound.add (p : Bound c g X A a) (q : Bound c g X B b) :
    Bound c g X (A+B) (a+b) := by
  obtain ⟨I,fi,f,u,v⟩ := p
  obtain ⟨J,fj,k,l,w⟩ := q
  refine ⟨I ⊕ J,inferInstance,Sum.elim f k,?_,?_⟩
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add u l
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add v w

theorem Bound.total {I : Type} (S : Finset I) {M : I → Sq X.D} {w : I → ℝ}
    (p : ∀ i, Bound c g X (M i) (w i)) :
    Bound c g X (∑ i ∈ S, M i) (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bound.zero c g X
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p i).add ih

theorem Bound.lower [Nonempty X.D] (h : Ordinary c g) (e : Expanding g)
    (p : Bound c g X 1 b) : symRadius c g X ≤ b := by
  classical
  obtain ⟨I,fi,f,u,v⟩ := p
  have : Nonempty I := by
    by_contra! he
    have z : (1 : Sq X.D) ≤ 0 := by simpa using u
    exact one_ne_zero (le_antisymm z zero_le_one)
  exact (instrument_closed h X (fun i => (f i).Y) (fun i => (f i).U)
    (fun i => (f i).nn) (Or.inr ⟨u,e⟩) (fun i => (f i).le)).trans v

end RayForms
#print axioms RayForms.Branch
#print axioms RayForms.Branch.val
#print axioms RayForms.Branch.gram
#print axioms RayForms.Bound
#print axioms RayForms.Branch.nn_val
#print axioms RayForms.Bound.nonneg
#print axioms RayForms.Bound.weaken
#print axioms RayForms.Bound.unit
#print axioms RayForms.Bound.single
#print axioms RayForms.Bound.zero
#print axioms RayForms.Bound.add
#print axioms RayForms.Bound.total
#print axioms RayForms.Bound.lower
