import SphereData
import MatrixAdjust

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid PeakForms ExteriorPowers Real
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L] {I : Type*} {p : I → L → ℝ}
    {N : I → ∀ W : Packet L, Sq W.D}

theorem slope_lower {v : L → ℝ} (nn : ∀ l, 0 ≤ v l) (tot : ∑ l, v l = 1)
    (y : L → ℝ) : -(∑ l, |y l|) ≤ slope v y := by
  let a := -(∑ l, |y l|)
  calc
    a = ∑ l, v l * a := by rw [← Finset.sum_mul, tot, one_mul]
    _ ≤ slope v y := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (nn l)
      exact (neg_le_neg (Finset.single_le_sum (fun j _ => abs_nonneg (y j))
        (Finset.mem_univ l))).trans (neg_abs_le _)

theorem inverse_floor {D : Type} [Fintype D] [DecidableEq D] {A : Sq D} {b : ℝ}
    (h : A.PosDef) (pb : 0 < b) (hi : A ≤ b • (1 : Sq D)) {x : D → ℂ}
    (u : star x ⬝ᵥ x = 1) : 1 / b ≤ inverseForm A x := by
  have a := reverse_scale_order h Matrix.PosDef.one pb.le hi
  rw [inv_one] at a
  have d := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp a).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, one_mulVec, u, Complex.one_re,
    smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at d
  rw [div_le_iff₀ pb, mul_comm]
  exact sub_nonneg.mp d

theorem envelope_positive (n : ∀ i, Compatible (N i)) (ne : Nonempty I)
    (nn : ∀ i l, 0 ≤ p i l) (tot : ∀ i, ∑ l, p i l = 1)
    (ar : ∀ i (W : Packet L), N i W ≤ ∑ l, p i l • W.val l)
    (W : Packet L) (y : L → ℝ) (x : W.D → ℂ) (u : star x ⬝ᵥ x = 1) :
    0 < envelope p N W y x := by
  have : Nonempty W.D := by
    by_contra! h
    simp [dotProduct] at u
  obtain ⟨l, K, pl, pk, bounds⟩ := direction_interval W.hp
  have pos := mul_pos pk pl
  have hi (i) : N i W ≤ (K*l) • (1 : Sq W.D) := by
    refine (ar i W).trans ?_
    calc
      _ ≤ ∑ j, p i j • ((K*l) • (1 : Sq W.D)) :=
        Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left (bounds j).2 (nn i j)
      _ = _ := by rw [← Finset.sum_smul, tot, one_smul]
  refine (mul_pos (exp_pos (-(∑ j, |y j|))) (one_div_pos.mpr pos)).trans_le ?_
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact mul_le_mul (exp_le_exp.mpr (slope_lower (nn i) (tot i) y))
    (inverse_floor ((n i).pos W) pos (hi i) u) (one_div_pos.mpr pos).le (exp_pos _).le

end CircleLimits

#print axioms CircleLimits.slope_lower
#print axioms CircleLimits.inverse_floor
#print axioms CircleLimits.envelope_positive
