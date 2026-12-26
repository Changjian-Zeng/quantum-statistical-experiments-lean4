import SignReduction
import RayTraceBound

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {D O L : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]

def ClosedPowers (w : L → ℝ) : Prop := ∀ i, -1 < w i ∧ w i ≤ 1 ∧ w i ≠ 0

def associated (A : Sq D) : Sq D := (Aᴴ * A)⁻¹

def Step (Φ : CPTPMap D O) (A : Sq D) (B : Sq O) (s : ℝ) : Prop :=
  (s = 1 → Φ.apply (associated A) ≤ associated B) ∧
  (s < 1 → Full Φ A B s 0)

def Through (w : L → ℝ) (X Y : Packet L) : Prop :=
  ∃ Φ : CPTPMap X.D Y.D, ∀ i, Step Φ (X.val i) (Y.val i) (w i)

structure ClosedReading (w : L → ℝ) (f : Packet L → ℝ) : Prop where
  pos : ∀ X : Packet L, Nonempty X.D → 0 < f X
  add : ∀ X Y, f (X.sum Y) = f X + f Y
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  scalar : ∀ t : ℝ, f (lineTest w (fun _ => t)) = exp t
  mono : ∀ {X Y}, Through w X Y → f X ≤ f Y

variable {w : L → ℝ} {f : Packet L → ℝ}

theorem associated_pos {A : Sq D} (a : A.PosDef) : (associated A).PosDef :=
  (plus_gram_pos a).inv

theorem associated_sum {A : Sq D} {B : Sq O} (a : A.PosDef) (b : B.PosDef) :
    associated (blk A B) = blk (associated A) (associated B) := by
  unfold associated
  rw [show (blk A B)ᴴ = blk Aᴴ Bᴴ by
      rw [(show (blk A B).PosDef from positive_sum a b).isHermitian.eq,
        a.isHermitian.eq,b.isHermitian.eq],
    blk_mul,form_inv_sum (plus_gram_pos a) (plus_gram_pos b)]

theorem associated_prod {A : Sq D} {B : Sq O} (a : A.PosDef) (b : B.PosDef) :
    associated (A ⊗ₖ B) = associated A ⊗ₖ associated B := by
  unfold associated
  rw [conjTranspose_kronecker,← mul_kronecker_mul,form_inv_prod (plus_gram_pos a) (plus_gram_pos b)]

theorem associated_one : associated (1 : Sq D) = 1 := by simp [associated]

theorem associated_scale {A : Sq D} (a : A.PosDef) (x : ℝ) :
    associated (exp (-1 * x / 2) • A) = exp x • associated A := by
  unfold associated
  apply Matrix.inv_eq_right_inv
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (plus_gram_pos a).isUnit),
    smul_smul,smul_smul,← exp_add,← exp_add,show x + -1*x/2 + -1*x/2 = 0 by ring,
    exp_zero,one_smul]

theorem associated_line (x : ℝ) :
    associated (exp (-1 * x / 2) • (1:Sq D)) = exp x • (1:Sq D) := by
  rw [associated_scale Matrix.PosDef.one,associated_one]

theorem step_self (s : ℝ) (A : Sq D) : Step (CPTPMap.id D) A A s :=
  ⟨fun _ => (CPTPMap.id_apply _).le,fun _ => full_self A s⟩

theorem through_self (w : L → ℝ) (X : Packet L) : Through w X X :=
  ⟨CPTPMap.id X.D,fun _ => step_self _ _⟩

theorem line_zero (w : L → ℝ) : lineTest w (fun _ => 0) = Packet.one L := by
  unfold lineTest shiftBy Packet.one
  congr 1
  funext i
  simp

theorem ClosedReading.one (r : ClosedReading w f) : f (Packet.one L) = 1 := by
  simpa only [line_zero,exp_zero] using r.scalar 0

end PinOrd
#print axioms PinOrd.ClosedPowers
#print axioms PinOrd.associated
#print axioms PinOrd.Step
#print axioms PinOrd.Through
#print axioms PinOrd.ClosedReading
#print axioms PinOrd.associated_pos
#print axioms PinOrd.associated_sum
#print axioms PinOrd.associated_prod
#print axioms PinOrd.associated_one
#print axioms PinOrd.associated_scale
#print axioms PinOrd.associated_line
#print axioms PinOrd.step_self
#print axioms PinOrd.through_self
#print axioms PinOrd.line_zero
#print axioms PinOrd.ClosedReading.one
