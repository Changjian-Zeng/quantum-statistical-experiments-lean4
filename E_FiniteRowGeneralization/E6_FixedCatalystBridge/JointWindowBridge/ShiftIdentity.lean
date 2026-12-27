import WindowTurn

noncomputable section
namespace LieMemory
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {h d : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem shift_window_conjugation (U V M : Space d)
    (hu : U ∈ unitaryGroup (Fin d) ℂ) (hv : V ∈ unitaryGroup (Fin d) ℂ) :
    NormedSpace.exp (Uᴴ * M * U) =
      V * ((U * V)ᴴ * NormedSpace.exp M * (U * V)) * Vᴴ := by
  let W : (Space d)ˣ :=
    ⟨U, Uᴴ, mem_unitaryGroup_iff.mp hu, mem_unitaryGroup_iff'.mp hu⟩
  have he : NormedSpace.exp (Uᴴ * M * U) = Uᴴ * NormedSpace.exp M * U :=
    Matrix.exp_units_conj' W M
  have e : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hv
  rw [he, conjTranspose_mul]
  simp only [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [← Matrix.mul_assoc V Vᴴ, e, Matrix.one_mul]

theorem shift_identity (P Q : PulseData X a) {c : ℝ}
    (hd : Disjoint P.K (shiftPulse Q c).K)
    (ht : turn (anchor (X a)) c ∈ unitaryGroup (Fin d) ℂ)
    (T : LineData d)
    (hT : ∀ v ∈ Q.K, T.P v = (movingBase P c v)ᴴ * Q.line.P v * movingBase P c v)
    (ho : ∀ v ∉ Q.K, T.P v = 1) :
    ∀ᵐ u : ℝ, (appendShift P Q c).line.P u =
      edgeForward P.line u * T.P (u-c) * (edgeForward P.line u)ᴴ := by
  filter_upwards [edge_traces P.line, openTrace_ae P.compact (pulse_line_off P)]
    with u hg he
  rw [PulseData.line_eq, appendShift_Z P Q hd, Pi.add_apply]
  by_cases hq : u - c ∈ Q.K
  · have hs : u ∈ (shiftPulse Q c).K := ⟨u - c, hq, by dsimp; ring⟩
    have hp : u ∉ P.K := fun hh => Set.disjoint_left.mp hd hh hs
    have hz : (shiftPulse Q c).Z u =
        (turn (anchor (X a)) c)ᴴ * Q.Z (u - c) * turn (anchor (X a)) c := by
      simpa only [add_sub_cancel] using shiftPulse_Z Q c (u - c)
    rw [P.outside u hp, zero_add, hz, he hp, hT _ hq, Q.line_eq]
    simp only [movingBase, add_sub_cancel]
    exact shift_window_conjugation _ _ _ ht (openTrace_unitary P.compact (pulse_line_off P) hp)
  · have hs : u ∉ (shiftPulse Q c).K := by
      rw [shiftPulse_K]
      rintro ⟨v, hv, rfl⟩
      exact hq (by simpa only [add_sub_cancel_left] using hv)
    rw [(shiftPulse Q c).outside u hs, add_zero, ho _ hq, Matrix.mul_one, hg.2.2.2.2]
    exact (P.line_eq u).symm

end LieMemory
