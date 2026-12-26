import TranslatedPulse
import OpenEdge

noncomputable section
namespace LieMemory
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {h d : ℕ} {X : Fin h → Space d} {a : Fin h}

def movingBase (P : PulseData X a) (c u : ℝ) :=
  turn (anchor (X a)) c * openTrace P.line (c + u)

theorem pulse_line_off (P : PulseData X a) : ∀ u ∉ P.K, P.line.P u = 1 := by
  intro u hu
  rw [P.line_eq, P.outside u hu, NormedSpace.exp_zero]

theorem movingBase_continuous (P Q : PulseData X a) {c : ℝ}
    (hd : Disjoint P.K (shiftPulse Q c).K) :
    ContinuousOn (movingBase P c) Q.K := by
  have ht : Set.MapsTo (fun u => c + u) Q.K P.Kᶜ :=
    fun u hu hp => Set.disjoint_left.mp hd hp ⟨u, hu, rfl⟩
  exact continuousOn_const.mul ((openTrace_continuous P.compact (pulse_line_off P)).comp
    (show ContinuousOn (fun u : ℝ => c + u) Q.K by fun_prop) ht)

theorem movingBase_unitary (P Q : PulseData X a) {c : ℝ}
    (hd : Disjoint P.K (shiftPulse Q c).K) (u : ℝ) (hu : u ∈ Q.K) :
    movingBase P c u ∈ unitaryGroup (Fin d) ℂ := by
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  have ht : c + u ∉ P.K := fun hp => Set.disjoint_left.mp hd hp ⟨u, hu, rfl⟩
  exact (unitaryGroup (Fin d) ℂ).mul_mem (turn_unitary hh c)
    (openTrace_unitary P.compact (pulse_line_off P) ht)

theorem window_turn (P Q : PulseData X a) :
    ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
      (∀ n, Disjoint P.K (shiftPulse Q (c n)).K) ∧
      (∀ n, turn (anchor (X a)) (c n) ∈ unitaryGroup (Fin d) ℂ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Q.K,
        ‖movingBase P (c n) u - continued P.line Complex.I‖ < ε := by
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  have hr : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (turn (anchor (X a)) ∘ t) atTop (𝓝 1) := by
    by_cases hd : d = 0
    · subst d
      exact ⟨fun n => (n : ℝ), tendsto_natCast_atTop_atTop,
        tendsto_const_nhds.congr' (Eventually.of_forall fun _ => Subsingleton.elim _ _)⟩
    let _ : NeZero d := ⟨hd⟩
    exact recurrent_turns hh
  obtain ⟨t, ht, ht'⟩ := hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (shift_disjoint P Q))
  let c := fun n => t (n + N)
  have hs : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  have hc : Tendsto c atTop atTop := ht.comp hs
  have hc' : Tendsto (fun n => turn (anchor (X a)) (c n)) atTop (𝓝 1) := ht'.comp hs
  refine ⟨c, hc, fun n => hN (n+N) (by omega), fun n => turn_unitary hh (c n), ?_⟩
  have hf : Tendsto (@Prod.fst ℕ ℝ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n, (0:ℝ))] with p hp using hp.1
  have hg : Tendsto (@Prod.snd ℕ ℝ) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop ((0:ℕ), x)] with p hp using hp.2
  have hl := (hc'.comp hf).mul ((openTrace_top P.compact (pulse_line_off P)).comp hg)
  rw [Matrix.one_mul] at hl
  intro ε hε
  obtain ⟨⟨M, A⟩, hMA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hl ε hε)
  obtain ⟨B, hB⟩ := Q.compact.bddBelow
  filter_upwards [eventually_ge_atTop M, hc.eventually (eventually_ge_atTop (A - B))]
    with n hn hn' u hu
  have h : A ≤ c n + u := by linarith [show B ≤ u from hB hu]
  rw [← dist_eq_norm]
  exact hMA (n, c n + u) ⟨hn, h⟩

end LieMemory
