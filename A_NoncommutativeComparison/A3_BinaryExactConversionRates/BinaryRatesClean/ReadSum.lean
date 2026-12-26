import ReadMatrix
import ReadInverse

noncomputable section
namespace CircleRead
open Matrix QCert SphereCalculus SphereMoments JointGrid CongruentForms ExteriorPowers MeasureTheory

open scoped MatrixOrder ComplexOrder

theorem inverse_sum {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {A : Sq D} {B : Sq E} (a : A.PosDef) (b : B.PosDef) (x : D ⊕ E → ℂ) :
    inverseForm (fromBlocks A 0 0 B) x =
      inverseForm A (x ∘ Sum.inl) + inverseForm B (x ∘ Sum.inr) := by
  have i : (fromBlocks A 0 0 B)⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := form_inv_sum a b
  simp only [inverseForm, i, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero]
  simp [dotProduct]

variable {L : Type} [Fintype L] (k : PhaseLabel L) (X Y : Packet L)

theorem energy_sum (P : X.D ⊕ Y.D → Polynomial ℂ) :
    labelEnergy (X.sum Y) 0 k.pick P =
      labelEnergy X 0 k.pick (P ∘ Sum.inl) + labelEnergy Y 0 k.pick (P ∘ Sum.inr) := by
  unfold labelEnergy
  rw [← integral_add (label_int X 0 k.pick k.meas (P ∘ Sum.inl))
    (label_int Y 0 k.pick k.meas (P ∘ Sum.inr))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  simp only [labelForm, Pi.zero_apply, Real.exp_zero, one_mul]
  exact inverse_sum (X.hp (k.pick w)) (Y.hp (k.pick w)) (vecAt P (w ()))

theorem low_sum (x : X.D ⊕ Y.D → ℂ) :
    low k (X.sum Y) x = low k X (x ∘ Sum.inl) + low k Y (x ∘ Sum.inr) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε e
    obtain ⟨P,p,a⟩ := low_approx k X (x ∘ Sum.inl) (half_pos e)
    obtain ⟨Q,q,b⟩ := low_approx k Y (x ∘ Sum.inr) (half_pos e)
    let T := Sum.elim P Q
    have v : vecAt T 0 = x := by
      funext i
      cases i with
      | inl j => exact congrFun p j
      | inr j => exact congrFun q j
    exact (low_glb k (X.sum Y) x).1
      ⟨T,v,energy_sum k X Y T⟩ |>.trans
      (show labelEnergy X 0 k.pick P + labelEnergy Y 0 k.pick Q ≤ _ by linarith)
  · apply (low_glb k (X.sum Y) x).2
    rintro _ ⟨P,rfl,rfl⟩
    exact (add_le_add (low_le k X (P ∘ Sum.inl)) (low_le k Y (P ∘ Sum.inr))).trans_eq
      (energy_sum k X Y P).symm

theorem read_sum : readOp k (X.sum Y) = fromBlocks (readOp k X) 0 0 (readOp k Y) := by
  apply inverse_unique (read_pos k (X.sum Y)) (positive_sum (read_pos k X) (read_pos k Y))
  intro x
  refine (read_value k (X.sum Y) x).trans ((low_sum k X Y x).trans ?_)
  exact (congrArg₂ (· + ·) (read_value k X (x ∘ Sum.inl)).symm
    (read_value k Y (x ∘ Sum.inr)).symm).trans
      (inverse_sum (read_pos k X) (read_pos k Y) x).symm

end CircleRead

#print axioms CircleRead.inverse_sum
#print axioms CircleRead.energy_sum
#print axioms CircleRead.low_sum
#print axioms CircleRead.read_sum
