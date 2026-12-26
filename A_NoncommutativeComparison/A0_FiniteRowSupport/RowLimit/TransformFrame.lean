import TransformPivot

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

open RowMask (representative representative_row representative_eq)
variable [Fintype T] [Nonempty T]

def axis (X : Table T) (t i : T) : ℝ := 1 + if i = representative X t then 1 else 0

omit [Fintype T] [Nonempty T] in
theorem axis_pos (X : Table T) (t i : T) : 0 < axis X t i := by
  unfold axis
  split <;> norm_num

def frameTable (A : System X) : ArrayTable X where
  I := T
  row t i := totalMass A i * axis X t i
  nn t i := (mul_pos (total_pos A i) (axis_pos X t i)).le
  equal i j h := by simp only [axis,representative_eq h]
  inc _ _ _ _ _ := (mul_pos (total_pos _ _) (axis_pos _ _ _)).ne'
  common := ⟨Classical.arbitrary T,fun _ => (mul_pos (total_pos _ _) (axis_pos _ _ _)).ne'⟩

def frame (A : System X) : System X := state (frameTable A)

def level (A : System X) : ℝ := ∑ i, totalMass A i

theorem level_pos (A : System X) : 0 < level A :=
  Finset.sum_pos (fun _ _ => total_pos _ _) Finset.univ_nonempty

def extra (A : System X) : System X := state (weight X (level A) (level_pos A))

theorem frame_total (A : System X) : totalMass (frame A) = totalMass (A+extra A) := by
  rw [total_sum,extra,total_weight]
  funext t
  change (∑ i, totalMass A i * axis X t i) = totalMass A t + ∑ i, totalMass A i
  simp [axis,mul_add,Finset.sum_add_distrib,total_equal A _ _ (representative_row X t),add_comm]

theorem extra_sum (A B : System X) : extra (A+B) = extra A + extra B := by
  rw [extra,extra,extra,← scalar_sum]
  exact relabel_eq (Equiv.refl Unit) fun _ _ => by
    change level (A+B) = level A + level B
    simp only [level,total_sum,Pi.add_apply,Finset.sum_add_distrib]

theorem frame_sum (A B : System X) : frame (A+B) = frame A + frame B := by
  let : DecidableEq T := Classical.typeDecidableEq T
  apply Quotient.sound
  constructor
  · let K (i : T) (j : T ⊕ T) := Sum.elim (fun k => if k = i then (1:ℝ) else 0)
      (fun k => if k=i then 1 else 0) j
    refine ⟨K,fun i j => by change T ⊕ T at j; cases j <;> simp only [K,Sum.elim_inl,Sum.elim_inr] <;> split <;> norm_num,?_,?_⟩
    · intro j
      change ∑ i : T, K i j = 1
      change T ⊕ T at j
      cases j <;> simp [K]
    intro t i
    change T at i
    change ∑ j : T ⊕ T, K i j * Sum.elim
      (fun a => totalMass A a * axis X t a) (fun b => totalMass B b * axis X t b) j =
      totalMass (A+B) i * axis X t i
    simp [K,Fintype.sum_sum_type,total_sum,add_mul]
  let frac (M : System X) (i : T) := totalMass M i / totalMass (A+B) i
  let K (i : T ⊕ T) (j : T) := Sum.elim (fun k => if k=j then frac A k else 0)
    (fun k => if k=j then frac B k else 0) i
  have pos (M : System X) (i : T) : 0 ≤ frac M i :=
    div_nonneg (total_pos _ _).le (total_pos _ _).le
  refine ⟨K,?_,?_,?_⟩
  · intro i j
    change T ⊕ T at i
    change T at j
    cases i <;> simp only [K,Sum.elim_inl,Sum.elim_inr] <;> split <;> first | exact pos _ _ | exact le_rfl
  · intro j
    change T at j
    change ∑ i : T ⊕ T, K i j = 1
    simp [Fintype.sum_sum_type,K,frac,← add_div]
    rw [← Pi.add_apply,← total_sum,div_self (total_pos _ _).ne']
  intro t i
  change T ⊕ T at i
  change ∑ j : T, K i j * (totalMass (A+B) j * axis X t j) =
    Sum.elim (fun a => totalMass A a * axis X t a) (fun b => totalMass B b * axis X t b) i
  cases i <;> simp [K,frac,ite_mul,← mul_assoc,div_mul_cancel₀ _ (total_pos _ _).ne']

end RowTransform

#print axioms RowTransform.axis
#print axioms RowTransform.axis_pos
#print axioms RowTransform.frameTable
#print axioms RowTransform.frame
#print axioms RowTransform.level
#print axioms RowTransform.level_pos
#print axioms RowTransform.extra
#print axioms RowTransform.frame_total
#print axioms RowTransform.extra_sum
#print axioms RowTransform.frame_sum
