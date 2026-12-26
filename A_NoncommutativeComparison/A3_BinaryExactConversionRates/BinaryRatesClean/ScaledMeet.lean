import ScaledFraction
import ScaledRestriction
import MeetAverage

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

theorem link_column {D G F T : Type} [Fintype D] [Fintype G] [Fintype T]
    {L : Matrix G D ℂ} {J : Matrix D F ℂ} {V : Matrix G T ℂ} {M : Matrix T F ℂ}
    (h : L * J = V * M) (A : Sq G) :
    Jᴴ * (Lᴴ * A * L) * J = Mᴴ * (Vᴴ * A * V) * M := by
  calc
    _ = (L * J)ᴴ * A * (L * J) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [conjTranspose_mul, Matrix.mul_assoc]

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem scaled_meet (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) {E : Type} [Fintype E]
    {L : E → Matrix (v.D 1) (u.D 1) ℂ} {M : E → Matrix v.F u.F ℂ} {r s : ℝ}
    (hk : ∑ e, (L e)ᴴ * L e = 1)
    (hb : ∀ e, L e * (L e)ᴴ ≤ 1 ∧ L e * u.X 1 * (L e)ᴴ ≤ Real.exp r • v.X 1 ∧
      L e * u.J 1 = v.J 1 * M e) (hs : 0 < s) (hu : s < 1) :
    (∑ e, (M e)ᴴ * v.form 1 s * M e) ≤
      ((Fintype.card E : ℝ) * Real.exp (s*r)) • u.form 1 s ∧
    u.form 1 (-s) ≤ ((Fintype.card E : ℝ) * Real.exp (s*r)) •
      ∑ e, (M e)ᴴ * v.form 1 (-s) * M e := by
  have f (e : E) := scaled_fraction (chart_pd u hz 1) (chart_pd v hy 1)
    (hb e).1 (hb e).2.1 hs hu
  constructor
  · have a (e : E) : (M e)ᴴ * v.form 1 s * M e ≤ Real.exp (s*r) • u.form 1 s := by
      have b := (Matrix.le_iff.mp (f e).2).conjTranspose_mul_mul_same (u.J 1)
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.smul_mul,
        link_column (hb e).2.2] at b
      exact b
    exact (Finset.sum_le_sum (s := Finset.univ) fun e _ => a e).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,mul_smul,Nat.cast_smul_eq_nsmul])
  · obtain ⟨c, hc⟩ := single_floor (hz 1)
    obtain ⟨U, fu, x, P, p, pt, _⟩ := u.spectrum hz 1 hc
    have pos := (angle_fraction p pt (u.state hz 1).1 s).2.1.posSemidef
    have a := kraus_average pos hk (fun e => (f e).1)
    have b := (Matrix.le_iff.mp a).conjTranspose_mul_mul_same (u.J 1)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul] at b
    rw [Charts.form,neg_mul_neg]
    refine b.trans_eq ?_
    rw [mul_smul]
    conv_rhs => arg 2; rw [Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [link_column (hb e).2.2,Charts.form,neg_mul_neg,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul]

end AnchorLift
#print axioms AnchorLift.link_column
#print axioms AnchorLift.scaled_meet
