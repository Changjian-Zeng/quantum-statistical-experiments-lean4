import SectionInput
import SectionTop

noncomputable section
namespace TargetForms
open Matrix Real QCert JointGrid CongruentForms TraceStates PeakForms ExteriorPowers CircleLimits
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {L : Type}

def sideRate (f : Pairs L → Option L) (t : ℝ) (i : Pairs L) : ℝ :=
  Option.elim (f i) 1 (fun _ => t)

theorem side_rate_pos (f : Pairs L → Option L) {t : ℝ} (ht : 0 < t) (i : Pairs L) :
    0 < sideRate f t i := by
  unfold sideRate
  cases f i
  · exact one_pos
  · exact ht

variable [Fintype L] {θ : ℝ} {c : L → ℝ} {w : Pairs L → ℝ}
    {I : Type*} {p : I → Pairs L → ℝ} {N M : I → ∀ W : Packet (Pairs L), Sq W.D}

theorem coupled_weights (m : Matching (enlarged θ c) w) {t : ℝ} (ht : 0 < t) :
    weightFactor w (sideRate Prod.fst t) * weightFactor w (sideRate Prod.snd t) =
      t ^ (2 * θ) := by
  have l : (∑ i, log (sideRate Prod.fst t i) * degreePart w i) =
      log t * (1 - ∑ j, w (none, j)) := by
    have a := m.2.1
    rw [Fintype.sum_prod_type, Fintype.sum_option] at a
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [sideRate, Option.elim_none, Option.elim_some, log_one, zero_mul,
      Finset.sum_const_zero, zero_add, degreePart, m.2.1, div_one, ← Finset.mul_sum]
    congr 1
    linarith
  have r : (∑ i, log (sideRate Prod.snd t i) * degreePart w i) =
      log t * (1 - ∑ j, w (j, none)) := by
    have a := m.2.1
    rw [Fintype.sum_prod_type_right, Fintype.sum_option] at a
    rw [Fintype.sum_prod_type_right, Fintype.sum_option]
    simp only [sideRate, Option.elim_none, Option.elim_some, log_one, zero_mul,
      Finset.sum_const_zero, zero_add, degreePart, m.2.1, div_one, ← Finset.mul_sum]
    congr 1
    linarith
  have b := m.2.2 none
  rw [enlarged] at b
  rw [CongruentForms.weight_exp w (side_rate_pos Prod.fst ht),
    CongruentForms.weight_exp w (side_rate_pos Prod.snd ht), l, r,
    ← exp_add, rpow_def_of_pos ht, ← mul_add]
  congr 2
  linarith

theorem fixed_read {K D : Type} [Fintype D] [DecidableEq D]
    (R : ∀ W : Packet K, Sq W.D) {A B : K → Sq D}
    {ha : ∀ j, (A j).PosDef} {hb : ∀ j, (B j).PosDef} (eq : ∀ j, A j = B j) :
    R (packetOf A ha) = R (packetOf B hb) := by
  cases funext eq
  rfl

theorem side_scale {R : ∀ W : Packet (Pairs L), Sq W.D} (h : Compatible R)
    (a : ∀ y, R (scalarInput y) = exp (slope (degreePart w) y) • (1 : Sq Unit))
    (f : Pairs L → Option L) (X : Packet L) {t : ℝ} (ht : 0 < t) :
    R (sidePacket f (packetOf (fun j => t • X.val j) (fun j => (X.hp j).smul ht))) =
      weightFactor w (sideRate f t) • R (sidePacket f X) := by
  let Y := packetOf (fun j => t • X.val j) (fun j => (X.hp j).smul ht)
  have eq : R (sidePacket f Y) =
      R (stretchBy (sideRate f t) (side_rate_pos f ht) (sidePacket f X)) := by
    unfold sidePacket stretchBy
    apply fixed_read
    intro i
    change extended Y (f i) = sideRate f t i • extended X (f i)
    rw [sideRate]
    cases f i
    · exact (one_smul ℝ (1 : Sq X.D)).symm
    · rfl
  exact eq.trans (scale_of_scalar h a _ _ (side_rate_pos f ht))

theorem right_scalar (d : CircleLaw w p N M) (i : I) (e : p i = degreePart w) (y : Pairs L → ℝ) :
    M i (scalarInput y) = exp (slope (degreePart w) y) • (1 : Sq Unit) := by
  have eq : N i (conjInput (scalarInput y)) = N i (scalarInput y) := by
    unfold conjInput scalarInput
    apply fixed_read
    intro j
    change (exp (y j) • (1 : Sq Unit)).map star = exp (y j) • (1 : Sq Unit)
    rw [transpose_star (Matrix.PosDef.one.smul (exp_pos (y j))), transpose_smul, transpose_one]
  rw [d.cj, transpose_star ((d.right i).pos _), d.scalar i e] at eq
  have r := congrArg (fun A : Sq Unit => Aᵀ) eq
  change ((show Sq Unit from M i (scalarInput y))ᵀ)ᵀ =
    (exp (slope (degreePart w) y) • (1 : Sq Unit))ᵀ at r
  rw [transpose_transpose, transpose_smul, transpose_one] at r
  exact r

theorem coupled_sandwich {D : Type} [Fintype D] [DecidableEq D] (A B : Sq D)
    (hb : B.PosDef) (a b : ℝ) (hp : 0 < b) :
    CFC.sqrt (b • B) * (a • A) * CFC.sqrt (b • B) =
      (b * a) • (CFC.sqrt B * A * CFC.sqrt B) := by
  have q : CFC.sqrt (b • B) = Real.sqrt b • CFC.sqrt B := by
    have pos := (form_sqrt_pos hb).smul (Real.sqrt_pos.mpr hp)
    have eq : (Real.sqrt b • CFC.sqrt B) ^ 2 = b • B := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hp.le,
        CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
    rw [← eq, CFC.sqrt_sq _ pos.posSemidef.nonneg]
  rw [q]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  linear_combination a * Real.mul_self_sqrt hp.le

theorem coupled_scale (m : Matching (enlarged θ c) w) (d : CircleLaw w p N M)
    (i : I) (e : p i = w) (X : Packet L) {t : ℝ} (ht : 0 < t) :
    coupled (secondRead (M i)) (firstRead (N i))
      (packetOf (fun j => t • X.val j) (fun j => (X.hp j).smul ht)) =
      t ^ (2 * θ) • coupled (secondRead (M i)) (firstRead (N i)) X := by
  have k : p i = degreePart w := by
    rw [e]
    funext j
    rw [degreePart, m.2.1, div_one]
  unfold coupled firstRead secondRead
  rw [side_scale (d.left i) (d.scalar i k) Prod.fst X ht,
    side_scale (d.right i) (right_scalar d i k) Prod.snd X ht,
    ← coupled_weights m ht]
  exact coupled_sandwich (secondRead (M i) X) (firstRead (N i) X) ((d.left i).pos _)
    (weightFactor w (sideRate Prod.snd t)) _ (weight_pos w (side_rate_pos Prod.fst ht))

end TargetForms

#print axioms TargetForms.sideRate
#print axioms TargetForms.side_rate_pos
#print axioms TargetForms.coupled_weights
#print axioms TargetForms.fixed_read
#print axioms TargetForms.side_scale
#print axioms TargetForms.right_scalar
#print axioms TargetForms.coupled_sandwich
#print axioms TargetForms.coupled_scale
