import QuantumCommon.PulseWordSplitDual

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : StarSubalgebra ℂ (PulseSpace ι κ))

theorem pulse_split (H : PulseSpace ι κ) (hH : star H = H)
    (had : ∀ X ∈ G, H*X-X*H ∈ G) :
    ∃ C : PulseSpace ι κ, star C = C ∧ H-C ∈ G ∧ ∀ V ∈ G, Commute C V := by
  obtain ⟨U,hU,hp⟩ := pulse_sum_project G H
  let C := H-U
  have hc (V) (hV : V ∈ G) : pulseSumTrace (C*V) = 0 := by
    unfold C
    rw [sub_mul, map_sub, hp V hV, sub_self]
  have hc' (V) (hV : V ∈ G) : pulseSumTrace (star C * V) = 0 := by
    rw [pulse_sum_cycle, ← star_star V, ← star_mul, pulse_sum_star, hc _ (star_mem hV), star_zero]
  refine ⟨C, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply pulse_sum_unique G
    · unfold C
      rw [star_sub, hH, sub_sub_sub_cancel_left]
      exact G.sub_mem hU (G.star_mem' hU)
    intro V hV
    rw [sub_mul, map_sub, hc' V hV, hc V hV, sub_zero]
  · unfold C
    rw [sub_sub_cancel]
    exact hU
  · intro X hX
    apply sub_eq_zero.mp
    apply pulse_sum_unique G
    · unfold C
      rw [sub_mul, mul_sub, sub_sub_sub_comm]
      exact G.sub_mem (had X hX) (G.sub_mem (G.mul_mem hU hX) (G.mul_mem hX hU))
    intro V hV
    rw [sub_mul, map_sub, mul_assoc C, hc _ (G.mul_mem hX hV),
      mul_assoc X, pulse_sum_cycle X, mul_assoc C, hc _ (G.mul_mem hV hX), sub_zero]

end QuantumCommon
