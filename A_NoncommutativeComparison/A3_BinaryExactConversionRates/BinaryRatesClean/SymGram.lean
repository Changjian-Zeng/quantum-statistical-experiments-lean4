import WordGram
import StackOrder
import TypeFiber

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

def groupGram (G : J → Sq D) (n : ℕ) (t : ↥(typeSet J n)) : Sq (↥(typeSet D n)) :=
  (multiplicity n t.val : ℝ) • ((symColumn D n)ᴴ * mixedGram G (reprWord t) * symColumn D n)

theorem group_sum (G : J → Sq D) (n : ℕ) :
    (∑ t, groupGram G n t) =
      (symColumn D n)ᴴ * tensorPowerMat (∑ j, G j) n * symColumn D n := by
  let f (a : Fin n → J) := (symColumn D n)ᴴ * mixedGram G a * symColumn D n
  have e := type_fiber f (fun a b h => mixed_same G h)
  rw [← mixed_sum G n,Matrix.mul_sum,Matrix.sum_mul]
  simpa only [groupGram,Nat.cast_smul_eq_nsmul ℝ,f] using e

theorem group_cover {L : Type} {g : Packet L → ℝ} (G : J → Sq D) (n : ℕ)
    (h : Covers g (∑ j, G j)) : Covers g (∑ t, groupGram G n t) := by
  rw [group_sum]
  rcases h with eq | ⟨lo,he⟩
  · left
    rw [eq,tensorPowerMat_one,Matrix.mul_one,sym_iso]
  refine Or.inr ⟨?_,he⟩
  have ps := (indexOrder_tensor_mono Matrix.PosSemidef.one (Matrix.le_iff.mp lo) n).conjTranspose_mul_mul_same (symColumn D n)
  rw [tensorPowerMat_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,sym_iso] at ps
  exact Matrix.le_iff.mpr ps

end CongruentForms
#print axioms CongruentForms.groupGram
#print axioms CongruentForms.group_sum
#print axioms CongruentForms.group_cover