import WeightedRoot

noncomputable section
namespace ArcOrder
open Matrix JointGrid CircleRead CircleLimits TargetForms SlopeForms QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {L : Type} [Fintype L]

theorem partner_weighted (i : PhaseLabel L) (X Y : Packet L)
    (R : Matrix X.D Y.D ℂ) (z : L → ℝ)
    (h : ∀ l, X.val l * R = Real.exp (z l) • (R * Y.val l)) :
    partner i X * R = Real.exp (CircleLimits.slope (freq i) z) • (R * partner i Y) := by
  simpa only [partner, freq_reflect] using read_weighted (reflect i) X Y R z h

theorem weighted_sandwich {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    {M S : Sq D} {N T : Sq O} {R : Matrix D O ℂ} {a b : ℝ}
    (m : M.PosDef) (n : N.PosDef)
    (f : M * R = Real.exp a • (R * N)) (g : S * R = Real.exp b • (R * T)) :
    (CFC.sqrt M * S * CFC.sqrt M) * R =
      Real.exp (a + b) • (R * (CFC.sqrt N * T * CFC.sqrt N)) := by
  have e := sqrt_weighted m n f
  rw [Matrix.mul_assoc, e, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc _ S R,
    g, Matrix.mul_smul, ← Matrix.mul_assoc _ R T, e, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, ← Real.exp_add,
    ← Real.exp_add, show a/2 + b + a/2 = a+b by ring]
  simp only [Matrix.mul_assoc]

theorem pair_slope (p : Pairs L → ℝ) (z : L → ℝ) :
    CircleLimits.slope p (fun l => l.1.elim 0 z) +
      CircleLimits.slope p (fun l => l.2.elim 0 z) = ∑ l, z l * pairMass p l := by
  have f : CircleLimits.slope p (fun l => l.1.elim 0 z) =
      ∑ l, z l * ∑ j, p (some l, j) := by
    rw [CircleLimits.slope, Fintype.sum_prod_type, Fintype.sum_option]
    simp [mul_add, Finset.mul_sum, mul_comm]
  have g : CircleLimits.slope p (fun l => l.2.elim 0 z) =
      ∑ l, z l * ∑ j, p (j, some l) := by
    rw [CircleLimits.slope, Fintype.sum_prod_type_right, Fintype.sum_option]
    simp [mul_add, Finset.mul_sum, mul_comm]
  simp only [f,g,pairMass,mul_add,Finset.sum_add_distrib]

theorem pair_weighted (i : PhaseLabel (Pairs L)) (X Y : Packet L)
    (R : Matrix X.D Y.D ℂ) (z : L → ℝ)
    (h : ∀ l, X.val l * R = Real.exp (z l) • (R * Y.val l)) :
    TargetForms.overlap (readOp i) (partner i) X * R =
      Real.exp (∑ l, z l * pairMass (freq i) l) •
        (R * TargetForms.overlap (readOp i) (partner i) Y) := by
  have e (l : Option L) :
      extended X l * R = Real.exp (l.elim 0 z) • (R * extended Y l) := by
    cases l with
    | none => simp [extended]
    | some l => exact h l
  rw [← pair_slope]
  refine weighted_sandwich (R := R) (M := firstRead (readOp i) X) (N := firstRead (readOp i) Y)
    (S := secondRead (partner i) X) (T := secondRead (partner i) Y)
    (read_pos i (sidePacket Prod.fst X)) (read_pos i (sidePacket Prod.fst Y)) ?_ ?_
  · exact read_weighted i (sidePacket Prod.fst X) (sidePacket Prod.fst Y) R
      (fun l => l.1.elim 0 z) (fun l => e l.1)
  · exact partner_weighted i (sidePacket Prod.snd X) (sidePacket Prod.snd Y) R
      (fun l => l.2.elim 0 z) (fun l => e l.2)

end ArcOrder
#print axioms ArcOrder.partner_weighted
#print axioms ArcOrder.weighted_sandwich
#print axioms ArcOrder.pair_slope
#print axioms ArcOrder.pair_weighted
