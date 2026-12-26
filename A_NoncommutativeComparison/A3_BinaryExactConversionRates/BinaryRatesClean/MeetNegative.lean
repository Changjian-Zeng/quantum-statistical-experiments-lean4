import MeetPower
import SumSquare

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype E] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {K : E → Matrix G I ℂ}
    {s : ℝ}

omit [DecidableEq G] in
theorem kraus_average {X : Sq I} {Y : Sq G} (p : X.PosSemidef)
    (hk : ∑ e, (K e)ᴴ * K e = 1) (h : ∀ e, K e * X * (K e)ᴴ ≤ Y) :
    X ≤ (Fintype.card E : ℝ) • ∑ e, (K e)ᴴ * Y * K e := by
  apply (sum_square p (fun e => (K e)ᴴ * K e) hk).trans
  refine smul_le_smul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
  intro e _
  have a := (Matrix.le_iff.mp (h e)).conjTranspose_mul_mul_same (K e)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at a
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using a

theorem meet_negative (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (i : Fin 2)
    (hs : 0 < s) (hu : s < 1) :
    u.form i (-s) ≤ (Fintype.card E : ℝ) •
      ∑ e, (meetKraus u v K e)ᴴ * v.form i (-s) * meetKraus u v K e := by
  obtain ⟨a, ha⟩ := single_floor (hz i)
  obtain ⟨U, fu, x, P, p, pt, _⟩ := u.spectrum hz i ha
  have pos := (angle_fraction p pt (u.state hz i).1 s).2.1.posSemidef
  obtain ⟨link, complete, _⟩ := line_kraus u v hz hy hk hb i
  have a := kraus_average pos complete (fun e => (line_power u v hz hy hk hb i e hs hu).2.1)
  have b := (Matrix.le_iff.mp a).conjTranspose_mul_mul_same (u.J i)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul] at b
  rw [Charts.form, neg_mul_neg]
  apply b.trans_eq
  congr 1
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [← Matrix.mul_assoc (u.J i)ᴴ, ← Matrix.mul_assoc (u.J i)ᴴ, ← conjTranspose_mul,
    link, conjTranspose_mul, Matrix.mul_assoc _ (lineKraus u v K i e), link,
    Charts.form, neg_mul_neg]
  simp only [Matrix.mul_assoc]

theorem meet_order (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) :
    (∑ e, (meetKraus u v K e)ᴴ * meetKraus u v K e = 1) ∧
    ∀ (i : Fin 2) (s : ℝ), 0 < s → s < 1 →
      (∀ e, meetKraus u v K e * (u.form i s)⁻¹ * (meetKraus u v K e)ᴴ ≤ (v.form i s)⁻¹) ∧
      u.form i (-s) ≤ (Fintype.card E : ℝ) •
        ∑ e, (meetKraus u v K e)ᴴ * v.form i (-s) * meetKraus u v K e :=
  ⟨(meet_kraus u v hz hy hk hb).2, fun i _ hs hu =>
    ⟨fun e => meet_inverse u v hz hy hk hb i e hs hu, meet_negative u v hz hy hk hb i hs hu⟩⟩

end ArcOrder
#print axioms ArcOrder.kraus_average
#print axioms ArcOrder.meet_negative
#print axioms ArcOrder.meet_order
