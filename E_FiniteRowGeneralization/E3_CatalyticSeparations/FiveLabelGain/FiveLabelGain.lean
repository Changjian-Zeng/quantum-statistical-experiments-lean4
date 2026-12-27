import FivePlain
import FiveInstrument

namespace FiveLabelGain
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker

theorem source_ray (g : G) (p : Bool) :
    X (.inr (g,p)) = vecProj (((1 / Real.sqrt 2 : ℝ) : ℂ) • ray g p) := by
  rw [X_ray]
  have hs : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 1/2 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  simp only [Matrix.smul_apply, vecProj_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    RCLike.star_def, Complex.conj_ofReal]
  rw [← hs]
  ring

theorem target_noncommuting (g : G) (p : Bool) :
    Y (.inl ()) * Y (.inr (g,p)) ≠ Y (.inr (g,p)) * Y (.inl ()) := by
  intro he
  have hz := congrArg (fun M : Matrix Tgt Tgt ℂ => M 0 1) he
  cases p <;> norm_num [Y, Matrix.mul_apply, Fin.sum_univ_two, sign] at hz

theorem exact_with_Z :
    Exact (fun i => X i ⊗ₖ Z i) (fun i => Y i ⊗ₖ Z i) := by
  obtain ⟨Φ,_,h⟩ := channel_exists
  exact ⟨Φ,h⟩

/-- One channel returns every faithful diagonal label state along with the requested target.
    The same eleven rows have no exact channel on the source alone. -/
theorem strict_gain :
    Fintype.card Row = 11 ∧ Fintype.card Src = 6 ∧ Fintype.card Tgt = 2 ∧
    Fintype.card G = 5 ∧
    (∀ i, IsQuantumState (X i) ∧ IsQuantumState (Y i)) ∧
    (∀ i, IsFaithfulState (Z i) ∧ Z i = diagonal (fun t => (label i t : ℂ)) ∧
      LinearMap.range (Z i).mulVecLin = ⊤) ∧
    (∃ Φ : CPTPMap Domain Codomain, Φ.krausLen = 95 ∧
      ∀ i, Φ.apply (X i ⊗ₖ Z i) = Y i ⊗ₖ Z i) ∧
    ¬ Exact X Y := by
  refine ⟨?_, ?_, ?_, ?_, fun i => ⟨X_state i, Y_state i⟩,
    fun i => ⟨Z_faithful i, rfl, Z_range i⟩, channel_exists, no_plain⟩
  all_goals norm_num [Row, Src, G, Tgt]

end FiveLabelGain
