import MaskPad

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}


@[simp] theorem Letter.one_mul (v : Letter X) : 1*v = v := by ext; simp
@[simp] theorem Letter.mul_one (v : Letter X) : v*1 = v := by ext; simp

theorem Character.value_mul (hf : Character F) (x y : Letter X) :
    value F (x*y) = value F x * value F y := by

  have e := hf.total (join (single x) (single y))
  change F (state (single x) * state (single y)) =
    ∑ a : Option Unit × Option Unit, value F (atIndex (join (single x) (single y)) a) at e
  rw [hf.mul,Fintype.sum_prod_type] at e
  simp only [Fintype.sum_option,Fintype.sum_unique] at e
  change F (state (single x)) * F (state (single y)) =
    value F (1*1) + value F (1*y) + (value F (x*1) + value F (x*y)) at e
  simp only [Letter.one_mul,Letter.mul_one,hf.value_one] at e
  unfold value at e ⊢
  rw [hf.one] at e ⊢
  nlinarith

def splitPair (x y : Letter X) : Option Unit → Letter X := fun u => u.elim x (fun _ => y)

theorem reaches_pair (x y : Letter X) :
    reaches (state (single (x+y))) (state (padded (splitPair x y))) := by
  let K (i : Option Unit) (j : Option (Option Unit)) :=
    if j.map (fun _ => ()) = i then (1:ℝ) else 0
  refine ⟨K,fun i j => by unfold K; split <;> norm_num,?_,?_⟩
  · intro j
    change ∑ i : Option Unit, K i j = 1
    simp [K]
  intro t i
  change Option Unit at i
  change ∑ j : Option (Option Unit), K i j * (padded (splitPair x y)).row t j =
    (single (x+y)).row t i
  cases i <;> simp [K,Fintype.sum_option,padded,single,splitPair]

theorem Additive.value_pair (hf : Additive F) (x y : Letter X) :
    F (state (padded (splitPair x y))) = F 1 + (value F x + value F y) := by
  rw [hf.pad,Fintype.sum_option,Fintype.sum_unique]
  rfl

def Smaller (F : RowCompare.System X → ℝ) := ∀ A B, reaches A B → F B ≤ F A
def Larger (F : RowCompare.System X → ℝ) := ∀ A B, reaches A B → F A ≤ F B

theorem Additive.super (hf : Additive F) (hm : Smaller F) (x y : Letter X) :
    value F x + value F y ≤ value F (x+y) := by
  have h := hm _ _ (reaches_pair x y)
  rw [hf.value_pair] at h
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le h)

theorem Additive.sub (hf : Additive F) (hm : Larger F) (x y : Letter X) :
    value F (x+y) ≤ value F x + value F y := by
  have h := hm _ _ (reaches_pair x y)
  rw [hf.value_pair] at h
  exact sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))

end RowMask
