import ArcPhysical
import ArcCompact
import PowerUnique

/-! Ordered eigenvalues for the two variational means in the stated sandwich order. -/
noncomputable section
namespace ArcFamily
open Matrix QCert JointGrid CongruentForms PeakForms SingleSign RegularBridge WindowBridge
open QuantumCommon BlockDiagMemory Real TraceStates ExteriorPowers CircleRead TargetForms SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem ordinary_physical (h : Ordinary c g) (total : ∑ l, c l = 1) : Physical c g := by
  refine ⟨h.nonneg, total, h.pos, h.add, h.mul, h.scalar, h.unitary, fun X Y map => ?_⟩
  cases isEmpty_or_nonempty X.D with
  | inl empty =>
    rw [ordinary_empty h X]
    cases isEmpty_or_nonempty Y.D with
    | inr ny => exact (h.pos _ ny).le
    | inl ey => rw [ordinary_empty h Y]
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inl empty =>
      obtain ⟨Φ, _⟩ := map
      obtain ⟨x⟩ := nx
      have e := congrArg (fun Z : Sq X.D => Z x x) Φ.trace_preserving
      simp [Matrix.sum_apply, Matrix.mul_apply] at e
    | inr ny =>
      by_contra! bad
      have gap := log_lt_log (h.pos Y ny) bad
      let W : Bool → Packet L := fun b => if b then X else Y
      have nw : ∀ j, Nonempty (W j).D := by
        intro j
        cases j
        · exact ny
        · exact nx
      obtain ⟨s, close⟩ := finite_phases h Bool W nw _ (show 0 < (log (g X) - log (g Y)) / 3
        from div_pos (sub_pos.mpr gap) (by norm_num))
      have d := value_physical s h.nonneg total
      have e := log_le_log (d.pos X nx) (d.channel X Y map)
      rw [total] at close
      have near (b) := abs_lt.mp (close b)
      have l : log (g X) - log (value s X) < (log (g X) - log (g Y)) / 3 := (near true).2
      have r : -((log (g X) - log (g Y)) / 3) < log (g Y) - log (value s Y) := (near false).1
      linarith

theorem direct_positive (a b : PhaseLabel (Option L)) (X : Packet L) :
    (directPair a b X).PosDef := by
  let A : ∀ W : Packet L, Sq W.D := fun W => directRead (reflect a) (withIdentity W)
  let B : ∀ W : Packet L, Sq W.D := fun W => directRead b (withIdentity W)
  exact coupled_pos (A := A) (B := B) (X := X)
    (direct_exists (reflect a) (withIdentity X)).exists.choose_spec.1
    (direct_exists b (withIdentity X)).exists.choose_spec.1

theorem direct_power_positive (a b : PhaseLabel (Option L)) (t : ℝ) (X : Packet L) :
    (raisedRead (2 * t) (directPair a b) X).PosDef := by
  obtain ⟨P, x, p, hx, e⟩ := mass_spectrum (direct_positive a b X)
  rw [raisedRead, ← e, mass_power p hx]
  exact eval_definite (fun i => (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg)
    p.total (fun i => rpow_pos_of_pos (hx i) _)

def ArcColumn (a b : PhaseLabel (Option L)) (t : ℝ) (X : Packet L) (x : Column X) : Prop :=
  Antitone x ∧ ∃ e : Fin (Fintype.card X.D) ≃ X.D, ∀ i,
    x i = (direct_power_positive a b t X).1.eigenvalues (e i)

theorem arc_column_iff (s : Partition c) (X : Packet L) (x : Column X) :
    ArcColumn (leftLabel s.label) (rightLabel s.label) s.index.θ X x ↔
      EigenColumn (operator_compatible s) X x := by
  let a := leftLabel s.label
  let b := rightLabel s.label
  let t := s.index.θ
  let P := direct_power_positive a b t X
  let Q := (operator_compatible s).pos X
  have tr (q : ℝ) : traceValue (raisedRead (2*t) (directPair a b)) q X =
      traceValue (operator s) q X := by
    rw [joint_trace_power (direct_positive a b), operator_trace]
    exact direct_trace s.label X _
  obtain ⟨u, hu⟩ := powers_unique P.eigenvalues_pos Q.eigenvalues_pos (by
    intro n
    have e := tr ((n+1 : ℕ) : ℝ)
    rw [trace_eigen X P, trace_eigen X Q] at e
    simp only [Real.rpow_natCast] at e
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using congrArg Complex.ofReal e)
  constructor
  · rintro ⟨m, f, hf⟩
    exact ⟨m, f.trans u, fun i => (hf i).trans (hu (f i))⟩
  · rintro ⟨m, f, hf⟩
    refine ⟨m, f.trans u.symm, fun i => (hf i).trans ?_⟩
    exact ((hu (u.symm (f i))).trans (congrArg Q.1.eigenvalues (u.apply_symm_apply _))).symm

theorem simultaneous_roots (h : Physical c g)
    {J : Type} [Fintype J] (W : J → Packet L) (nw : ∀ j, Nonempty (W j).D)
    (x : Columns W) (hx : ∀ j, Roots g (W j) (x j)) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : ℝ) (a b : PhaseLabel (Option L)) (y : Columns W),
      0 < t ∧ t ≤ 1 ∧ Steps a ∧ Steps b ∧
      (∀ l, freq a (some l) + freq b (some l) = 2 * t * c l) ∧
      freq a none + freq b none = 2 * (1 - t) ∧
      (∀ j, ArcColumn a b t (W j) (y j)) ∧ ∀ j k, |log (x j k) - log (y j k)| < ε := by
  obtain ⟨s, y, ey, near⟩ := finite_columns h.ordinary h.total (operator_compatible (c := c))
    (finite_phase_peak h.ordinary) W x hx nw he
  obtain ⟨m, z⟩ := marginal_data s h.total
  exact ⟨s.index.θ, leftLabel s.label, rightLabel s.label, y, s.index.ht, s.index.hu,
    left_steps s.finite, right_steps s.finite, m, z, fun j => (arc_column_iff s _ _).mpr (ey j), near⟩

end ArcFamily
