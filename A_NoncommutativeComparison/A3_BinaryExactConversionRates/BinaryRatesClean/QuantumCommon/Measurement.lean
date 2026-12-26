import QuantumCommon.Section
import QuantumErasure.Readout

/-! Finite POVM lifts. Compression adapts QuantumErasure.Lift
    to an arbitrary finite outcome set without a rank assumption. -/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem compress (W : Matrix ι κ ℂ) (K : Matrix κ ι ℂ) (hk : W * K * W = W)
    (D H : Matrix κ κ ℂ) (hD : D.PosSemidef) (hH : H.PosSemidef)
    (hs : D + H = Wᴴ * W) :
    Wᴴ * (Kᴴ * D * K) * W = D := by
  let J := K * W - 1
  have hj : W * J = 0 := by
    dsimp [J]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hk, sub_self]
  have hj' : Jᴴ * D * J + Jᴴ * H * J = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hs, Matrix.mul_assoc, Matrix.mul_assoc, hj,
      Matrix.mul_zero, Matrix.mul_zero]
  have hdz : Jᴴ * D * J = 0 :=
    le_antisymm ((le_add_of_nonneg_right (hH.conjTranspose_mul_mul_same J).nonneg).trans
      hj'.le) (hD.conjTranspose_mul_mul_same J).nonneg
  have he : D * J = 0 := by
    obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
    rw [Matrix.star_eq_conjTranspose] at ha
    have haj : A * J = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Aᴴ, ← ha,
        ← Matrix.mul_assoc, hdz]
    rw [ha, Matrix.mul_assoc, haj, Matrix.mul_zero]
  have ht : D * (K * W) = D := by
    dsimp [J] at he
    rw [Matrix.mul_sub, Matrix.mul_one] at he
    exact sub_eq_zero.mp he
  have ht' : (K * W)ᴴ * D = D := by
    simpa only [Matrix.conjTranspose_mul, hD.isHermitian.eq] using congrArg Matrix.conjTranspose ht
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_assoc _ D, Matrix.mul_assoc _ _ W, Matrix.mul_assoc D, ht, ht']

/-- Lift a finite positive decomposition of a Gram matrix to a POVM. The
orthogonal complement of the preparation is assigned to one available label. -/
theorem lift_povm {α ο : Type} [Fintype α] [DecidableEq α]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] (A : Matrix ι α ℂ)
    (D : ο → Matrix α α ℂ) (hp : ∀ j, (D j).PosSemidef) (hs : (∑ j, D j) = Aᴴ * A) :
    ∃ E : ο → Matrix ι ι ℂ, (∀ j, (E j).PosSemidef) ∧ (∑ j, E j) = 1 ∧
      ∀ j, Aᴴ * E j * A = D j := by
  obtain ⟨K, hk, hproj⟩ := orthogonalSection A
  obtain ⟨j₀⟩ := ‹Nonempty ο›
  let R := 1 - A * K
  have hr : R.PosSemidef := by
    have h : Rᴴ * R = R := by
      unfold R
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, hproj, sub_self, sub_zero]
      have hh := congrArg Matrix.conjTranspose hproj
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hproj] at hh
      rw [← hh]
    exact h ▸ Matrix.posSemidef_conjTranspose_mul_self R
  have hz : R * A = 0 := by
    unfold R
    rw [Matrix.sub_mul, Matrix.one_mul, hk, sub_self]
  let E := fun j => Kᴴ * D j * K + if j = j₀ then R else 0
  refine ⟨E, ?_, ?_, ?_⟩
  · intro j
    apply ((hp j).conjTranspose_mul_mul_same K).add
    split
    · exact hr
    · exact Matrix.PosSemidef.zero
  · unfold E
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
      hs, Matrix.mul_assoc Kᴴ, Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Kᴴ,
      ← Matrix.conjTranspose_mul, hproj]
    simp [R]
  · intro j
    have hrest : (∑ i ∈ Finset.univ.erase j, D i).PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => hp i
    have he : D j + ∑ i ∈ Finset.univ.erase j, D i = Aᴴ * A := by
      rw [Finset.add_sum_erase _ D (Finset.mem_univ j), hs]
    have hc := compress A K hk (D j) _ (hp j) hrest he
    unfold E
    split
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Aᴴ R, hz, Matrix.mul_zero,
        add_zero, hc]
    · rw [add_zero, hc]

/-- One channel reads every matrix compressed by the same preparation A.
Its outputs are diagonal, and its probabilities are linear in X. -/
theorem multi_readout {α ο : Type} [Fintype α] [DecidableEq α]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] (A : Matrix ι α ℂ) :
    ∀ (D : ο → Matrix α α ℂ), (∀ j, (D j).PosSemidef) → (∑ j, D j) = Aᴴ * A →
    ∃ Φ : CPTPMap ι ο, ∀ X : Matrix α α ℂ,
      Φ.apply (A * X * Aᴴ) = diagonal (fun j => (D j * X).trace) := by
  intro D hp hs
  obtain ⟨E, hE, hsum, hc⟩ := lift_povm A D hp hs
  obtain ⟨Φ, hΦ⟩ := QuantumErasure.channel_of_effects E hE hsum
  refine ⟨Φ, fun X => ?_⟩
  rw [hΦ]
  congr 1
  funext j
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hc]

end QuantumCommon
