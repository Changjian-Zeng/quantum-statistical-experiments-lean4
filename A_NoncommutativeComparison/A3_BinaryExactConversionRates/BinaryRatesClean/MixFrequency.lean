import PowerMix
import MixLabel

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory Filter Topology
open scoped Classical

theorem spin_gate {s t : Set (Unit → ℂ)} (h : MeasurableSet s) (k : MeasurableSet t) :
    Tendsto (spinMean s (fun w => (gate t w).re)) atTop
      (𝓝 ((directions Unit).real s * (directions Unit).real t)) := by
  rw [← gate_mass k]
  apply power_mix h _ (gate_int k) (C := 1)
  apply Eventually.of_forall
  intro w
  have ht := (gate_real t w).2
  rw [abs_of_nonneg ht.1]
  exact ht.2

theorem toggle_freq {L : Type} (i j : PhaseLabel L) {s : Set (Unit → ℂ)}
    (h : MeasurableSet s) :
    Tendsto (fun n => freq (toggle i j h n)) atTop
      (𝓝 ((directions Unit).real s • freq i + (directions Unit).real sᶜ • freq j)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  refine ((spin_gate h (i.meas l)).add (spin_gate h.compl (j.meas l))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine (spin_piece h (gate_int (i.meas l)) (gate_int (j.meas l)) hn).symm.trans ?_
  refine Eq.trans ?_ (gate_mass ((toggle i j h n).meas l))
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  by_cases e : w ∈ s <;> simp [gate, toggle, e, Set.indicator]

end CircleRead

#print axioms CircleRead.spin_gate
#print axioms CircleRead.toggle_freq
