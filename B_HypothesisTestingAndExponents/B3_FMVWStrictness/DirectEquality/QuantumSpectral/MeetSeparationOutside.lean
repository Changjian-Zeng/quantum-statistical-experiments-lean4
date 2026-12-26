import QuantumSpectral.MeetSeparation
import QuantumSpectral.TensorMomentContract
import QuantumSpectral.FarThresholdPrune

/-! A single linear coordinate kills the whole unwanted Gram ball. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {X Y B C : Space d}

theorem meet_fixed (pb : B.PosSemidef) (le : Y * Yᴴ ≤ B) : supportProj B * Y = Y := by
  obtain ⟨U,rfl,_⟩ := (moment_contract_iff pb Y).mp le
  unfold supportProj
  rw [← Matrix.mul_assoc, matPosRpow_mul_matPosRpow pb.isHermitian,zero_add]

theorem meet_outside (pb : B.PosSemidef) (pc : C.PosSemidef)
    (h : X ∈ hull (singleSet B ∪ singleSet C)) (off : supportProj B * X ≠ X) :
    X ∈ hull (singleSet C) := by
  obtain ⟨i,j,ij⟩ : ∃ i j, (supportProj B * X) i j ≠ X i j := by
    by_contra! e
    exact off (Matrix.ext e)
  let l := fun Y : Space d => (supportProj B * Y) i j - Y i j
  have lp : Poly l := by
    simp only [l,Matrix.mul_apply]
    apply Poly.sub _ (Poly.entry i j)
    apply poly_sum
    intro k
    exact (Poly.const _).mul (Poly.entry k j)
  apply hull_cut (singleSet_compact pc) h lp (sub_ne_zero.mpr ij)
  rintro Y (hy|hy)
  · unfold singleSet at hy ⊢
    rw [single_gram_balls pc]
    rw [single_gram_balls pb] at hy
    rcases hy with small|le
    · exact Or.inl (Or.inl small)
    · right
      unfold l
      rw [meet_fixed pb le,sub_self]
  · exact Or.inl hy

end QuantumSpectral

#print axioms QuantumSpectral.meet_fixed
#print axioms QuantumSpectral.meet_outside
