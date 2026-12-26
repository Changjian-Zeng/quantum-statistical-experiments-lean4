import QuantumDivergenceIdentification.FrameSum
import QuantumDivergenceIdentification.PacketLaws

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 450000

structure Operator where
  val : ∀ x : Frame, Sq x.D
  weight : ℝ
  pos : ∀ x, (val x).PosDef
  prod : ∀ x y, val (x.prod y) = val x ⊗ₖ val y
  sum : ∀ x y, val (x.sum y) = blk (val x) (val y)
  link : ∀ (x y : Frame) (U : Matrix x.D y.D ℂ) (z : ℝ),
    (∀ i t, x.val i t * U = exp (-t*z) • (U * y.val i t)) →
    val x * U = exp (weight*z) • (U * val y)

def atom (i : Fin 2) (t : ℝ) : Operator where
  val := fun x => x.val i t
  weight := -t
  pos := fun x => x.pos _ _
  prod := fun _ _ => rfl
  sum := fun _ _ => rfl
  link := fun _ _ _ _ h => h _ _

def identity : Operator where
  val := fun _ => 1
  weight := 0
  pos := fun _ => Matrix.PosDef.one
  prod := fun _ _ => one_kronecker_one.symm
  sum := fun _ _ => fromBlocks_one.symm
  link := by intros; simp

def invert (a : Operator) : Operator where
  val := fun x => (a.val x)⁻¹
  weight := -a.weight
  pos := fun x => (a.pos x).inv
  prod := by
    intro x y
    rw [a.prod]
    exact form_inv_prod (a.pos x) (a.pos y)
  sum := by
    intro x y
    rw [a.sum]
    exact form_inv_sum (a.pos x) (a.pos y)
  link := by
    intro x y U z h
    have e := a.link x y U z h
    have ex := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (a.pos x).isUnit)
    have ey := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (a.pos y).isUnit)
    have t := congrArg (fun B => (a.val x)⁻¹ * B * (a.val y)⁻¹) e
    simp only [← Matrix.mul_assoc, ex,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul] at t
    rw [Matrix.mul_assoc _ (a.val y),ey,Matrix.mul_one] at t
    rw [neg_mul,exp_neg,t,inv_smul_smul₀ (exp_pos _).ne']

def sandwich (a b : Operator) : Operator where
  val := fun x => CFC.sqrt (a.val x) * b.val x * CFC.sqrt (a.val x)
  weight := a.weight + b.weight
  pos := by
    intro x
    have r := (form_sqrt_pos (a.pos x)).isUnit
    have p := (b.pos x).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt (a.val x))
    rw [form_root_self] at p
    exact p.posDef_iff_isUnit.mpr ((r.mul (b.pos x).isUnit).mul r)
  prod := by
    intro x y
    rw [a.prod,b.prod]
    change CFC.sqrt (a.val x ⊗ₖ a.val y) * (b.val x ⊗ₖ b.val y) *
      CFC.sqrt (a.val x ⊗ₖ a.val y) = _
    rw [form_sqrt_prod (a.pos x) (a.pos y),← mul_kronecker_mul,← mul_kronecker_mul]
  sum := by
    intro x y
    rw [a.sum,b.sum]
    change CFC.sqrt (blk (a.val x) (a.val y)) * blk (b.val x) (b.val y) *
      CFC.sqrt (blk (a.val x) (a.val y)) =
      blk (CFC.sqrt (a.val x) * b.val x * CFC.sqrt (a.val x))
          (CFC.sqrt (a.val y) * b.val y * CFC.sqrt (a.val y))
    rw [form_sqrt_sum (a.pos x) (a.pos y),blk_mul,blk_mul]
  link := by
    intro x y U z h
    rw [add_mul]
    exact weighted_sandwich (a.pos x) (a.pos y) (a.link x y U z h) (b.link x y U z h)

variable {L : Type} (f : L → Operator)

def inputs (x : Frame) : Packet L := packetOf (fun i => (f i).val x) (fun i => (f i).pos x)

theorem inputs_prod (x y : Frame) : inputs f (x.prod y) = (inputs f x).prod (inputs f y) := by
  unfold inputs packetOf Packet.prod
  congr 1
  exact funext fun i => (f i).prod x y

theorem inputs_sum (x y : Frame) : inputs f (x.sum y) = (inputs f x).sum (inputs f y) := by
  unfold inputs packetOf Packet.sum
  congr 1
  exact funext fun i => (f i).sum x y

variable [Fintype L]
def read (j : PhaseLabel L) : Operator where
  val := fun x => directRead j (inputs f x)
  weight := ∑ l, (f l).weight * freq j l
  pos := fun x => (single_factor j).pos (inputs f x)
  prod := by
    intro x y
    apply Eq.trans _ ((single_factor j).mul (inputs f x) (inputs f y))
    rw [direct_eq,direct_eq]
    exact read_reindex (reflect j) (inputs f (x.prod y)) ((inputs f x).prod (inputs f y))
      (Equiv.refl (x.D × y.D)) (fun i => (f i).prod x y)
  sum := by
    intro x y
    apply Eq.trans _ ((single_factor j).sum (inputs f x) (inputs f y))
    rw [direct_eq,direct_eq]
    exact read_reindex (reflect j) (inputs f (x.sum y)) ((inputs f x).sum (inputs f y))
      (Equiv.refl (x.D ⊕ y.D)) (fun i => (f i).sum x y)
  link := by
    intro x y U z h
    rw [direct_eq,direct_eq]
    have e := partner_weighted j (inputs f x) (inputs f y) U (fun l => (f l).weight*z)
      (fun l => (f l).link x y U z h)
    rw [show CircleLimits.slope (freq j) (fun l => (f l).weight*z) =
      (∑ l, (f l).weight * freq j l)*z by
        rw [CircleLimits.slope,Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring] at e
    exact e

end QuantumDivergenceIdentification
