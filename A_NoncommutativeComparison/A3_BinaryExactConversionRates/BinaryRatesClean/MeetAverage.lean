import ScaledFraction

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I G J E : Type} [Fintype I] [DecidableEq I] [Fintype G] [Fintype J]
    [Fintype E] {Z : Fin 2 → Sq I} {K : E → Matrix G I ℂ}

theorem sum_square {X : Sq I} (p : X.PosSemidef) (R : J → Sq I) (h : ∑ e, R e = 1) :
    X ≤ (Fintype.card J : ℝ) • ∑ e, (R e)ᴴ * X * R e := by
  have t : (∑ e, (R e)ᴴ) = 1 := by rw [← conjTranspose_sum,h,conjTranspose_one]
  have k (e f : J) : (R e)ᴴ * X * R f + (R f)ᴴ * X * R e ≤
      (R e)ᴴ * X * R e + (R f)ᴴ * X * R f := by
    apply Matrix.le_iff.mpr
    convert p.conjTranspose_mul_mul_same (R e - R f) using 1
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have a := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun f _ => k e f))
  simp only [Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, t,h,
    Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ, ← Finset.smul_sum] at a
  rw [Nat.cast_smul_eq_nsmul]
  rw [← two_smul ℝ,← two_smul ℝ] at a
  exact (smul_le_smul_iff_of_pos_left (two_pos : (0 : ℝ) < 2)).mp a

theorem kraus_average {X : Sq I} {Y : Sq G} (p : X.PosSemidef)
    (hk : ∑ e, (K e)ᴴ * K e = 1) (h : ∀ e, K e * X * (K e)ᴴ ≤ Y) :
    X ≤ (Fintype.card E : ℝ) • ∑ e, (K e)ᴴ * Y * K e := by
  apply (sum_square p (fun e => (K e)ᴴ * K e) hk).trans
  refine smul_le_smul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
  intro e _
  have a := (Matrix.le_iff.mp (h e)).conjTranspose_mul_mul_same (K e)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at a
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using a

theorem chart_pd (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) :
    (u.X i).PosDef := by
  obtain ⟨c, hc⟩ := single_floor (hz i)
  obtain ⟨U, fu, x, P, p, pt, _⟩ := u.spectrum hz i hc
  have he : binEval P x = u.X i := by simpa only [binEval, Complex.coe_smul] using p.expand
  rw [← he]
  exact fraction_definite (fun j => (atAngle_proj_pos (p.herm j) (p.idem j)).nonneg) pt p.pos

end AnchorLift
#print axioms AnchorLift.sum_square
#print axioms AnchorLift.kraus_average
#print axioms AnchorLift.chart_pd
