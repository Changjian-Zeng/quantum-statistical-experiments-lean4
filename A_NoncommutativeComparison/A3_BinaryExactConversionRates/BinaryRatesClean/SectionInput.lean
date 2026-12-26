import JointWeights
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
open CircleLimits SphereMoments
variable {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

abbrev Pairs (L : Type) := Option L × Option L

def extended (X : Packet L) : Option L → Sq X.D
  | none => 1
  | some i => X.val i

theorem extended_pos (X : Packet L) (i : Option L) : (extended X i).PosDef := by
  cases i with
  | none => exact Matrix.PosDef.one
  | some i => exact X.hp i

def sidePacket (f : Pairs L → Option L) (X : Packet L) : Packet (Pairs L) :=
  packetOf (fun i => extended X (f i)) fun i => extended_pos X (f i)

def pairedPacket (X Y : Packet L) : Packet (Pairs L) :=
  ((sidePacket Prod.fst X).prod (conjInput (invInput (sidePacket Prod.fst Y)))).prod
    ((conjInput (sidePacket Prod.snd X)).prod (invInput (sidePacket Prod.snd Y)))

omit [Fintype D] [DecidableEq D] in
theorem transpose_star {A : Sq D} (a : A.PosDef) : A.map star = Aᵀ := by
  change (Aᴴ)ᵀ = _
  rw [a.1.eq]

theorem augmented_eq (X Y : Packet L) (i : Option L) :
    augmented X Y i = (extended X i)ᵀ ⊗ₖ (extended Y i)⁻¹ := by
  cases i with
  | none => rw [augmented,extended,extended,transpose_one,inv_one,one_kronecker_one]
  | some i => rfl

theorem paired_matrix (X Y : Packet L) :
    (pairedPacket X Y).val = doubled (augmented X Y) := by
  funext i
  change ((extended X i.1 ⊗ₖ ((extended Y i.1)⁻¹).map star) ⊗ₖ
    ((extended X i.2).map star ⊗ₖ (extended Y i.2)⁻¹)) = _
  rw [transpose_star (extended_pos Y i.1).inv,transpose_star (extended_pos X i.2),
    doubled,augmented_eq,augmented_eq]
  rfl

def firstRead (N : ∀ W : Packet (Pairs L), Sq W.D) (X : Packet L) : Sq X.D :=
  N (sidePacket Prod.fst X)

def secondRead (M : ∀ W : Packet (Pairs L), Sq W.D) (X : Packet L) : Sq X.D :=
  M (sidePacket Prod.snd X)

variable {N M : ∀ W : Packet (Pairs L), Sq W.D}

theorem paired_inverse (n : Compatible N) (m : Compatible M)
    (cj : ∀ W, N (conjInput W) = (M W).map star)
    (iv : ∀ W, N (invInput W) = (M W)⁻¹) (X Y : Packet L) :
    (N (pairedPacket X Y))⁻¹ =
    ((firstRead N X)⁻¹ ⊗ₖ (firstRead N Y)ᵀ) ⊗ₖ
      (((secondRead M X)⁻¹)ᵀ ⊗ₖ secondRead M Y) := by
  have hx : (firstRead N X).PosDef := n.pos _
  have hy : (firstRead N Y).PosDef := n.pos _
  have ax : (secondRead M X).PosDef := m.pos _
  have ay : (secondRead M Y).PosDef := m.pos _
  unfold pairedPacket
  simp only [compatible_product n,cj,iv,reverse_inverse n m iv]
  change (((firstRead N X ⊗ₖ ((firstRead N Y)⁻¹).map star) ⊗ₖ
    ((secondRead M X).map star ⊗ₖ (secondRead M Y)⁻¹)))⁻¹ = _
  rw [transpose_star hy.inv,transpose_star ax]
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    ← transpose_mul,← transpose_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ax.isUnit),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ay.isUnit),
    transpose_one,transpose_one,one_kronecker_one,one_kronecker_one]
end TargetForms
#print axioms TargetForms.Pairs
#print axioms TargetForms.extended
#print axioms TargetForms.extended_pos
#print axioms TargetForms.sidePacket
#print axioms TargetForms.pairedPacket
#print axioms TargetForms.transpose_star
#print axioms TargetForms.augmented_eq
#print axioms TargetForms.paired_matrix
#print axioms TargetForms.firstRead
#print axioms TargetForms.secondRead
#print axioms TargetForms.paired_inverse
