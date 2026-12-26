import CircleData

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid PeakForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L : Type} {N M : ∀ W : Packet L, Sq W.D}

theorem reverse_inverse (n : Compatible N) (m : Compatible M)
    (iv : ∀ X, N (invInput X) = (M X)⁻¹) (W : Packet L) :
    M (invInput W) = (N W)⁻¹ := by
  have same : N (invInput (invInput W)) = N W := by
    have i : (1 : Sq W.D)ᴴ * 1 = 1 := by simp
    have j : (1 : Sq W.D) * (1 : Sq W.D)ᴴ = 1 := by simp
    have a := n.unitary W (invInput (invInput W)) (1 : Sq W.D) i j
      (fun l => by
        change (1 : Sq W.D) * W.val l = ((W.val l)⁻¹)⁻¹ * 1
        rw [Matrix.one_mul, Matrix.mul_one, nonsing_inv_nonsing_inv _
          ((isUnit_iff_isUnit_det _).mp (W.hp l).isUnit)])
    change (1 : Sq W.D) * N W = (show Sq W.D from N (invInput (invInput W))) * 1 at a
    rw [Matrix.one_mul, Matrix.mul_one] at a
    exact a.symm
  rw [iv] at same
  have e : (M (invInput W))⁻¹ = N W := same
  rw [← e]
  exact (nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (m.pos (invInput W)).isUnit)).symm

variable [Fintype L] {v : L → ℝ}

theorem reverse_arithmetic (m : Compatible M)
    (cj : ∀ X, N (conjInput X) = (M X).map star)
    (ar : ∀ W, N W ≤ ∑ l, v l • W.val l) (W : Packet L) :
    M W ≤ ∑ l, v l • W.val l := by
  have a := ar (conjInput W)
  rw [cj] at a
  change ((M W)ᴴ)ᵀ ≤ ∑ l, v l • ((W.val l)ᴴ)ᵀ at a
  have e := (Matrix.le_iff.mp a).transpose
  rw [transpose_sub, transpose_sum, transpose_transpose, (m.pos W).1.eq] at e
  simp only [transpose_smul, transpose_transpose, (W.hp _).1.eq] at e
  exact Matrix.le_iff.mpr e

theorem harmonic_of_reverse (n : Compatible N) (m : Compatible M)
    (cj : ∀ X, N (conjInput X) = (M X).map star)
    (iv : ∀ X, N (invInput X) = (M X)⁻¹)
    (ar : ∀ W, N W ≤ ∑ l, v l • W.val l) (W : Packet L) :
    (N W)⁻¹ ≤ ∑ l, v l • (W.val l)⁻¹ := by
  have b := reverse_arithmetic m cj ar (invInput W)
  rw [reverse_inverse n m iv W] at b
  exact b

end CircleLimits

#print axioms CircleLimits.reverse_inverse
#print axioms CircleLimits.reverse_arithmetic
#print axioms CircleLimits.harmonic_of_reverse
