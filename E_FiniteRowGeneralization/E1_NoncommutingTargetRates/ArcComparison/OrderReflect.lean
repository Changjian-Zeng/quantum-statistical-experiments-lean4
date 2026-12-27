import OrderAdjoint
import OrderSigns
import FormUnitary
import MinusInput
import MinusScalar

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {L D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
    [DecidableEq L] {X : L → Sq D} {Y : L → Sq G}

def mirrorAt (b : L) (X : L → Sq D) (i : L) : Sq D :=
  if i = b then X b else reflection (X b) (X i)

theorem mirror_pos (b : L) (hx : ∀ i, (X i).PosDef) (i : L) : (mirrorAt b X i).PosDef := by
  unfold mirrorAt
  split
  · exact hx b
  exact form_sandwich_pos (hx b) (hx i)

def mirror (b : L) (X : Packet L) : Packet L :=
  packetOf (mirrorAt b X.val) (mirror_pos b X.hp)

theorem mirror_twice (b : L) (X : Packet L) : mirror b (mirror b X) = X := by
  have h : mirrorAt b (mirrorAt b X.val) = X.val := by
    funext i
    by_cases hi : i = b
    · simp [hi,mirrorAt]
    simp only [mirrorAt,ite_eq_right hi,ite_true,reflection]
    exact sandwich_back (form_sqrt_pos (X.hp b)) (X.hp i)
  change packetOf (mirrorAt b (mirrorAt b X.val)) _ = packetOf X.val X.hp
  unfold packetOf
  congr 1

theorem mirror_sum (b : L) (X Y : Packet L) :
    mirror b (X.sum Y) = (mirror b X).sum (mirror b Y) := by
  unfold mirror packetOf Packet.sum
  congr 1
  change mirrorAt b (fun i => blk (X.val i) (Y.val i)) =
    fun i => blk (mirrorAt b X.val i) (mirrorAt b Y.val i)
  funext i
  by_cases hi : i = b
  · simp [mirrorAt,hi]
  simp only [mirrorAt,ite_eq_right hi,reflection,form_sqrt_sum (X.hp b) (Y.hp b),
    form_inv_sum (X.hp i) (Y.hp i),blk_mul]

theorem mirror_prod (b : L) (X Y : Packet L) :
    mirror b (X.prod Y) = (mirror b X).prod (mirror b Y) := by
  unfold mirror packetOf Packet.prod
  congr 1
  change mirrorAt b (fun i => X.val i ⊗ₖ Y.val i) =
    fun i => mirrorAt b X.val i ⊗ₖ mirrorAt b Y.val i
  funext i
  by_cases hi : i = b
  · simp [mirrorAt,hi]
  simp only [mirrorAt,ite_eq_right hi,reflection,form_sqrt_prod (X.hp b) (Y.hp b),
    form_inv_prod (X.hp i) (Y.hp i),← mul_kronecker_mul]

theorem mirror_unitary (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (U : Matrix G D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (e : ∀ i, U * X i = Y i * U) : ∀ i, U * mirrorAt b X i = mirrorAt b Y i * U := by
  intro i
  by_cases hi : i = b
  · simpa only [hi,mirrorAt,ite_true] using e b
  have link := form_sqrt_unitary (hx b) (hy b) hu hv (e b)
  simp only [mirrorAt,ite_eq_right hi,reflection]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,link,Matrix.mul_assoc _ U,
    form_inv_unitary (hx i) (hy i) (e i),← Matrix.mul_assoc,Matrix.mul_assoc _ U,
    link,← Matrix.mul_assoc]

def mirrorLog (b : L) (x : L → ℝ) (i : L) := if i = b then x b else x b - x i

theorem mirror_scalar (b : L) (x : L → ℝ) :
    mirror b (scalarInput x) = scalarInput (mirrorLog b x) := by
  unfold mirror scalarInput packetOf
  congr 1
  funext i
  by_cases hi : i = b
  · simp [mirrorAt,mirrorLog,hi]
  simp only [mirrorAt,mirrorLog,ite_eq_right hi,reflection]
  rw [root_line,inv_line,smul_mul_assoc,Matrix.one_mul,smul_smul,smul_mul_assoc,
    Matrix.one_mul,smul_smul,← exp_add,← exp_add]
  congr 2
  ring

variable [Fintype L]

def mirrorCoeff (b : L) (c : L → ℝ) (i : L) := if i = b then ∑ j, c j else -c i

theorem mirror_weight (b : L) (c x : L → ℝ) :
    (∑ i, mirrorLog b x i * c i) = ∑ i, x i * mirrorCoeff b c i := by
  have a : (∑ i ∈ Finset.univ.erase b, mirrorLog b x i * c i) =
      ∑ i ∈ Finset.univ.erase b, (x b - x i) * c i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [mirrorLog,ite_eq_right (Finset.ne_of_mem_erase hi)]
  have d : (∑ i ∈ Finset.univ.erase b, x i * mirrorCoeff b c i) =
      ∑ i ∈ Finset.univ.erase b, x i * -c i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [mirrorCoeff,ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [← Finset.sum_erase_add _ (fun i => mirrorLog b x i * c i) (Finset.mem_univ b),a,
    ← Finset.sum_erase_add _ (fun i => x i * mirrorCoeff b c i) (Finset.mem_univ b),d,
    mirrorLog,ite_eq_left rfl,mirrorCoeff,ite_eq_left rfl,
    ← Finset.sum_erase_add _ c (Finset.mem_univ b)]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
  ring

theorem mirror_degree (b : L) (c : L → ℝ) : ∑ i, mirrorCoeff b c i = c b := by
  have a : (∑ i ∈ Finset.univ.erase b, mirrorCoeff b c i) =
      ∑ i ∈ Finset.univ.erase b, -c i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [← Finset.sum_erase_add _ (mirrorCoeff b c) (Finset.mem_univ b),a,
    mirrorCoeff,ite_eq_left rfl,← Finset.sum_erase_add _ c (Finset.mem_univ b),
    Finset.sum_neg_distrib]
  ring

end OrderFamily
