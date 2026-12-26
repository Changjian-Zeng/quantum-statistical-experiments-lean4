import RowScalars
import RowView

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

abbrev Laws (X : Table T) := {Y : Table T // Y ∈ domain X}

def joint {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : Table T) : Table T where
  I := A.I ⊕ B.I
  row i := Sum.elim (fun a => (1-p) * A.row i a) (fun b => p * B.row i b)
  nonneg i j := by
    cases j with
    | inl a => exact mul_nonneg (sub_nonneg.mpr hp.2.le) (A.nonneg i a)
    | inr b => exact mul_nonneg hp.1.le (B.nonneg i b)
  norm i := by
    simp [Fintype.sum_sum_type,← Finset.mul_sum,A.norm,B.norm]

theorem joint_mem {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : Laws X) :
    joint hp A.val B.val ∈ domain X := by
  obtain ⟨a,ha⟩ := A.property.2
  have pos := sub_pos.mpr hp.2
  refine ⟨⟨?_,?_⟩,.inl a,fun i => mul_ne_zero pos.ne' (ha i)⟩
  · intro i j e
    simp only [joint,A.property.1.1 i j e,B.property.1.1 i j e]
  intro i j e k h
  cases k with
  | inl k => exact mul_ne_zero pos.ne' (A.property.1.2 i j e k (right_ne_zero_of_mul h))
  | inr k => exact mul_ne_zero hp.1.ne' (B.property.1.2 i j e k (right_ne_zero_of_mul h))

def blend (p : ℝ) (A B : Laws X) : Laws X :=
  if hp : p ∈ Set.Ioo (0:ℝ) 1 then ⟨_,joint_mem hp A B⟩ else if p=1 then B else A

def record (A : Laws X) := lift X A.val A.property

def layer (A : Laws X) := Layer.block (record A)

theorem record_joint {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (A B : Laws X) :
    record (blend p A B) = state (weight X (1-p) (sub_pos.mpr hp.2)) * record A +
      state (weight X p hp.1) * record B := by
  rw [blend,dite_eq_left hp]
  change state (embed _ (joint_mem hp A B)) =
    state (stack (join (weight X (1-p) (sub_pos.mpr hp.2)) (embed _ A.property))
      (join (weight X p hp.1) (embed _ B.property)))
  refine relabel_eq (Equiv.sumCongr (Equiv.uniqueProd A.val.I Unit).symm
    (Equiv.uniqueProd B.val.I Unit).symm) fun _ i => ?_
  cases i <;> rfl

theorem layer_blend {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (A B : Laws X) :
    layer (blend p A B) = coef X (1-p) * layer A + coef X p * layer B := by
  rcases hp.1.eq_or_lt with e|l
  · rw [← e]
    simp [blend,coef_zero,coef_one]
  rcases hp.2.eq_or_lt with e|r
  · rw [e]
    simp [blend,coef_zero,coef_one]
  unfold layer coef
  rw [record_joint ⟨l,r⟩,dite_eq_left (sub_pos.mpr r),dite_eq_left l,
    layer_plus,layer_times,layer_times]

def couple [Fintype T] (hx : shared X) (A B : Laws X) : Laws X :=
  ⟨_,domain_tensor hx A.property B.property⟩

theorem layer_couple [Fintype T] (hx : shared X) (A B : Laws X) :
    layer (couple hx A B) = layer A * layer B := by
  change Layer.block (lift X _ (domain_tensor hx A.property B.property)) = _
  rw [lift_prod hx,layer_times]
  rfl

theorem layer_eq {A B : Laws X} (h : layer A = layer B) {f : Table T → ℝ}
    (hf : Normalized X f) : f A.val = f B.val := by
  have e := Layer.block.inj h
  have v := congrArg project e
  unfold record at v
  rw [project_lift,project_lift] at v
  exact le_antisymm (hf.mono _ A.property _ B.property v.le)
    (hf.mono _ B.property _ A.property v.ge)

end RowCompare

#print axioms RowCompare.Laws
#print axioms RowCompare.joint
#print axioms RowCompare.joint_mem
#print axioms RowCompare.blend
#print axioms RowCompare.record
#print axioms RowCompare.layer
#print axioms RowCompare.record_joint
#print axioms RowCompare.layer_blend
#print axioms RowCompare.couple
#print axioms RowCompare.layer_couple
#print axioms RowCompare.layer_eq
