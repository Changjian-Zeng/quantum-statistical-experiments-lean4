import SplitData

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix QuantumCommon
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

theorem hermitian_span {L : Type} {X : Packet L} {H : Sq X.D}
    (hh : H.IsHermitian) (hl : Links X X H) (P : Sq X.D → Prop) (zero : P 0)
    (add : ∀ A B, P A → P B → P (A+B)) (smul : ∀ (z : ℂ) A, P A → P (z • A))
    (proj : ∀ A, A.IsHermitian → A*A = A → Links X X A → P A) : P H := by
  have pos (A : Sq X.D) (ha : A.PosDef) (hc : Links X X A) : P A := by
    obtain ⟨U,fu,v,S,r⟩ := atAngle_spectrum ha.posSemidef
    rw [← r.expand]
    apply Finset.sum_induction _ P add zero
    intro j _
    apply smul
    exact proj _ (r.herm j) (r.idem j)
      (fun i => (WordFixed.mass_commute ha r (hc i).symm j).symm)
  have part (A : Sq X.D) (ha : A.IsHermitian) (hc : Links X X A) : P (1 + A*A) := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self A
    rw [ha.eq] at hp
    apply pos _ (Matrix.PosDef.one.add_posSemidef hp)
    intro i
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hc.comp hc i]
  have u := part (H + 1) (hh.add Matrix.isHermitian_one)
    (fun i => by rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hl i])
  have v := part (H - 1) (hh.sub Matrix.isHermitian_one)
    (fun i => by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hl i])
  have eq : 1 + (H+1)*(H+1) + (-1:ℂ) • (1 + (H-1)*(H-1)) = (4:ℂ) • H := by
    rw [neg_one_smul, show (4:ℂ) = 2+2 by norm_num, add_smul, two_smul ℂ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have h := smul (4:ℂ)⁻¹ _ (add _ _ u (smul (-1) _ v))
  rwa [eq, inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0)] at h

end TraceStates

#print axioms TraceStates.hermitian_span
