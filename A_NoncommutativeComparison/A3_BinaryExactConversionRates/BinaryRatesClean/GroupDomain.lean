import GroupIndex
import SymAction

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
set_option maxHeartbeats 1500000

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

def blockCols (D : Type) [Fintype D] [DecidableEq D] (t : ↥(typeSet J n)) :=
  piMat (fun j => symColumn D (t.val j))

def rawCols (D : Type) [Fintype D] [DecidableEq D] (t : ↥(typeSet J n)) :=
  (symColumn D n).submatrix (unpack D t).symm id

def splitIso (D : Type) [Fintype D] [DecidableEq D] (t : ↥(typeSet J n)) :=
  (blockCols D t)ᴴ * rawCols D t

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sym_row_sum (x : Fin n → D) :
    (∑ y, (symColumn D n * (symColumn D n)ᴴ) x y) = 1 := by
  let M : Matrix (Fin n → D) Unit ℂ := Matrix.of fun _ _ => 1
  have h := sym_projection M (fun _ _ _ _ => rfl)
  rw [← Matrix.mul_assoc] at h
  simpa only [Matrix.mul_apply,M,Matrix.of_apply,mul_one] using
    congrArg (fun B => B x ()) h

theorem sym_support (x y : Fin n → D)
    (h : (symColumn D n * (symColumn D n)ᴴ) x y ≠ 0) : wordType x = wordType y := by
  by_contra ne
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases e : wordType x = t.val
  · have f : wordType y ≠ t.val := fun a => ne (e.trans a.symm)
    simp [symColumn,f]
  simp [symColumn,e]

theorem block_row_sum (t : ↥(typeSet J n)) (x : ∀ j, Fin (t.val j) → D) :
    (∑ y, (blockCols D t * (blockCols D t)ᴴ) x y) = 1 := by
  rw [blockCols,piMat_star,piMat_mul]
  simp only [piMat_apply]
  rw [← Fintype.prod_sum (κ := fun j => Fin (t.val j) → D)
    (fun j y => (symColumn D (t.val j) * (symColumn D (t.val j))ᴴ) (x j) y)]
  simp [sym_row_sum]

theorem block_support (t : ↥(typeSet J n)) (x y : ∀ j, Fin (t.val j) → D)
    (h : (blockCols D t * (blockCols D t)ᴴ) x y ≠ 0) :
    wordType ((unpack D t).symm x) = wordType ((unpack D t).symm y) := by
  rw [blockCols,piMat_star,piMat_mul,piMat_apply] at h
  funext d
  rw [unpack_count t,unpack_count t,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j hj => congrFun (sym_support (x j) (y j) ?_) d
  exact fun e => h (Finset.prod_eq_zero hj e)

theorem split_range (D : Type) [Fintype D] [DecidableEq D] (t : ↥(typeSet J n)) :
    blockCols D t * splitIso D t = rawCols D t := by
  rw [splitIso,← Matrix.mul_assoc]
  ext x i : 1
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y, (blockCols D t * (blockCols D t)ᴴ) x y * rawCols D t x i := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (blockCols D t * (blockCols D t)ᴴ) x y = 0
      · rw [h,zero_mul,zero_mul]
      exact congrArg (_ * ·) (sym_eq (block_support t x y h).symm i)
    _ = _ := by rw [← Finset.sum_mul,block_row_sum,one_mul]

theorem split_iso (D : Type) [Fintype D] [DecidableEq D] (t : ↥(typeSet J n)) :
    (splitIso D t)ᴴ * splitIso D t = 1 := by
  have e : (splitIso D t)ᴴ = (rawCols D t)ᴴ * blockCols D t := by
    rw [splitIso,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [e,Matrix.mul_assoc,split_range,rawCols,conjTranspose_submatrix,
    submatrix_mul_equiv,sym_iso]
  rfl

end CongruentForms
#print axioms CongruentForms.blockCols
#print axioms CongruentForms.rawCols
#print axioms CongruentForms.splitIso
#print axioms CongruentForms.sym_row_sum
#print axioms CongruentForms.sym_support
#print axioms CongruentForms.block_row_sum
#print axioms CongruentForms.block_support
#print axioms CongruentForms.split_range
#print axioms CongruentForms.split_iso