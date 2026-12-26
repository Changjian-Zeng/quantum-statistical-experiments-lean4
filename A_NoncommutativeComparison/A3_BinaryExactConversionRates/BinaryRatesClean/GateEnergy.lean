import GateControl

noncomputable section
namespace CircleRead
open Matrix SphereMoments SphereCalculus MeasureTheory JointGrid Filter
open scoped Classical
set_option maxHeartbeats 900000

variable {L : Type} [Fintype L] {s : Set (Unit → ℂ)}

theorem gate_square (h : MeasurableSet s) (S : Polynomial ℂ) (n : ℕ) :
    Integrable (fun w : Unit → ℂ => ‖S.eval (w ()) - gate s w * w () ^ n‖ ^ 2)
      (directions Unit) := by
  have c : Continuous (fun w : Unit → ℂ => S.eval (w ())) :=
    S.continuous.comp (continuous_apply ())
  have i : Integrable (fun w : Unit → ℂ => ‖S.eval (w ()) - w () ^ n‖ ^ 2)
      (directions Unit) :=
    shell_int fun _ _ => (((c.sub ((continuous_apply ()).pow n)).norm).pow 2).continuousAt
  have j : Integrable (fun w : Unit → ℂ => ‖S.eval (w ())‖ ^ 2) (directions Unit) :=
    shell_int fun _ _ => (c.norm.pow 2).continuousAt
  refine (gate_piecewise h i j).congr (Eventually.of_forall fun w => ?_)
  by_cases a : w ∈ s <;> simp [gate, a]

theorem gate_branch (W : Packet L) (P Q : W.D → Polynomial ℂ)
    (h : MeasurableSet s) (n : ℕ) (k : PhaseLabel L) :
    Integrable (fun w : Unit → ℂ => labelForm W 0 (k.pick w)
      (if w ∈ s then vecAt P ((w ()) ^ n) else vecAt Q ((w ()) ^ n))) (directions Unit) := by
  have c (R : W.D → Polynomial ℂ) :
      Integrable (fun w : Unit → ℂ => labelForm W 0 (k.pick w) (vecAt R ((w ()) ^ n)))
        (directions Unit) :=
    menu_integrable (f := fun i w => labelForm W 0 i (vecAt R ((w ()) ^ n)))
      (fun i => (label_form_cont W 0 i).comp
        ((vec_cont R).comp ((continuous_apply ()).pow n))) k.pick (Set.toFinite _) k.meas
  refine (gate_piecewise h (c P) (c Q)).congr (Eventually.of_forall fun w => ?_)
  by_cases a : w ∈ s <;> simp [a]

theorem gate_energy (W : Packet L) (P Q : W.D → Polynomial ℂ)
    (e : vecAt P 0 = vecAt Q 0) {s : Set (Unit → ℂ)} (h : MeasurableSet s)
    (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ T : W.D → Polynomial ℂ, vecAt T 0 = vecAt P 0 ∧
      ∀ k : PhaseLabel L, labelEnergy W 0 k.pick T ≤
        (∫ w : Unit → ℂ, labelForm W 0 (k.pick w)
          (if w ∈ s then vecAt P ((w ()) ^ n) else vecAt Q ((w ()) ^ n))
          ∂directions Unit) + ε := by
  let _ := directions_prob Unit
  obtain ⟨R, r⟩ := gate_factor P Q e
  let F := fun (z : ℂ × ℂ) (i : L) =>
    labelForm W 0 i (vecAt Q z.1 + z.2 • vecAt R z.1)
  have c : Continuous F :=
    continuous_pi fun i => (label_form_cont W 0 i).comp
      (((vec_cont Q).comp continuous_fst).add
        (continuous_snd.smul ((vec_cont R).comp continuous_fst)))
  obtain ⟨K, b, t⟩ := gate_control F c (ε / 2) (half_pos p)
  filter_upwards [eventually_gt_atTop 0, gate_shift h (ε / 2 / K) (div_pos (half_pos p) b)]
    with n hn a
  obtain ⟨S, u, d, l⟩ := a
  obtain ⟨T, m, v⟩ := gate_poly Q R n hn S u
  refine ⟨T, m.trans e.symm, fun k => ?_⟩
  let G := fun w : Unit → ℂ => labelForm W 0 (k.pick w)
    (if w ∈ s then vecAt P ((w ()) ^ n) else vecAt Q ((w ()) ^ n))
  let E := fun w : Unit → ℂ => ‖S.eval (w ()) - gate s w * w () ^ n‖ ^ 2
  have gi : Integrable G (directions Unit) := gate_branch W P Q h n k
  have ei : Integrable E (directions Unit) := gate_square h S n
  have pi : Integrable (fun _ : Unit → ℂ => ε / 2) (directions Unit) := integrable_const _
  have err : Integrable (fun w => ε / 2 + K * E w) (directions Unit) :=
    pi.add (ei.const_mul K)
  have est : labelEnergy W 0 k.pick T ≤ ∫ w, G w + (ε / 2 + K * E w) ∂directions Unit := by
    refine integral_mono_ae (label_int W 0 k.pick k.meas T) (gi.add err) ?_
    filter_upwards [directions_unit Unit, l] with w hw sw
    have nw : ‖w () ^ n‖ = 1 := by rw [norm_pow, shift_unit_norm hw, one_pow]
    have gw : ‖gate s w * w () ^ n‖ ≤ 2 := by
      by_cases a : w ∈ s <;> simp [gate, a, nw]
    have eq : F (w () ^ n, gate s w * w () ^ n) (k.pick w) = G w := by
      by_cases a : w ∈ s <;> simp [F, G, gate, a, r]
    change labelForm W 0 (k.pick w) (vecAt T (w ())) ≤ G w + (ε / 2 + K * E w)
    rw [v, ← eq]
    exact t _ _ _ nw.le sw gw _
  rw [integral_add gi err, integral_add pi (ei.const_mul K), integral_const,
    probReal_univ, one_smul, integral_const_mul] at est
  have small : K * (∫ w, E w ∂directions Unit) < ε / 2 := (lt_div_iff₀' b).mp d
  exact est.trans (add_le_add_right (by linarith only [small]) _)

end CircleRead

#print axioms CircleRead.gate_square
#print axioms CircleRead.gate_branch
#print axioms CircleRead.gate_energy
