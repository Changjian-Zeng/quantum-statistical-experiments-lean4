import OrderData
import OrderContraction
import ArcPhysical
import SlopeFromPeak

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms PeakForms SlopeForms CircleRead ArcOrder
open ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 460000

variable {L : Type} [Fintype L] [DecidableEq L]
    {X Y : Packet L} {c : L → ℝ} {f : Packet L → ℝ} {R : ℝ} {b : L}

theorem elevated_upper (b : L) (s : ArcFamily.Partition c) (hd : 0 < ∑ i, c i) (hb : c b = 1) :
    Upper (mirrorCoeff b c) (elevated b s) := by
  have d := trace_law hd (operator_compatible s)
  refine ⟨⟨fun X => eval_nonneg d (mirror b X),fun X h => d.pos (mirror b X) h,
    elevated_mul b s,elevated_scalar b s hd⟩,?_,?_⟩
  · intro X Y
    rw [elevated,mirror_sum,d.add]
    rfl
  intro X Y h
  cases isEmpty_or_nonempty Y.D with
  | inl empty =>
    have : IsEmpty (mirror b Y).D := empty
    exact (d.empty _).trans_le (eval_nonneg d (mirror b X))
  | inr ny =>
    cases isEmpty_or_nonempty X.D with
    | inr nx => exact elevated_dpi b s hd hb h
    | inl empty =>
      obtain ⟨T,z⟩ := h
      have e := congrArg Matrix.trace (z b)
      have a := (Y.hp b).trace_pos
      rw [show X.val b = 0 from Subsingleton.elim _ _] at e
      simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_zero,Matrix.zero_mul,
        Finset.sum_const_zero,trace_zero] at e
      exact (a.ne e).elim

def upperTables (b : L) (X Y : Packet L) (R : ℝ) : Prop :=
  ∀ c : L → ℝ, (∀ i, 0 ≤ c i) → 1 < ∑ i, c i → c b = 1 →
    ∀ s : ArcFamily.Partition c, R * log (elevated b s Y) ≤ log (elevated b s X)

def lowerTables (X Y : Packet L) (R : ℝ) : Prop :=
  ∀ c : L → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
    ∀ s : ArcFamily.Partition c, log (value s X) ≤ R * log (value s Y)

theorem upper_simultaneous (r : Upper c f) (hb : 0 < c b) (hs : ∑ i, c i = 1)
    (hn : ∀ i, i ≠ b → c i ≤ 0) {J : Type} [Fintype J]
    (W : J → Packet L) (nw : ∀ j, Nonempty (W j).D) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ArcFamily.Partition (mirrorCoeff b c),
      ∀ j, |log (f (W j)) - log (elevated b s (W j))| < ε := by
  obtain ⟨s,e⟩ := finite_phases (r.ordinary hb hs hn) J (fun j => mirror b (W j)) nw ε he
  exact ⟨s,fun j => by simpa only [mirror_twice,elevated] using e j⟩

variable [Nonempty X.D] [Nonempty Y.D]

theorem upper_comparison (p : upperTables b X Y R)
    (r : Upper c f) (hb : 1 < c b) (hs : ∑ i, c i = 1) (hn : ∀ i, i ≠ b → c i ≤ 0) :
    R * log (f Y) ≤ log (f X) := by
  have d := r.ordinary (zero_lt_one.trans hb) hs hn
  have h := p _ d.nonneg (by rwa [mirror_degree]) (by rw [mirrorCoeff,ite_eq_left rfl,hs])
  let W : Bool → Packet L := fun j => mirror b (if j then X else Y)
  have nw : ∀ j, Nonempty (W j).D := by
    intro j
    cases j
    · exact inferInstanceAs (Nonempty Y.D)
    · exact inferInstanceAs (Nonempty X.D)
  let S : Set (Bool → ℝ) := {v | R * v false ≤ v true}
  have cl : IsClosed S :=
    isClosed_le (continuous_const.mul (continuous_apply false)) (continuous_apply true)
  have t := peak_log_closed d operator_compatible (finite_phase_peak d) W nw cl h
  change R * log (f (mirror b (mirror b Y))) ≤ log (f (mirror b (mirror b X))) at t
  rwa [mirror_twice,mirror_twice] at t

omit [DecidableEq L] in
theorem lower_comparison (p : lowerTables X Y R)
    (r : Lower c f) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) :
    log (f X) ≤ R * log (f Y) := by
  have d := r.ordinary hc hs
  have t := slope_from_peak (X := X) (Y := Y) (R := R)
    d operator_compatible (finite_phase_peak d) (fun i => by
      rw [hs,mul_neg,neg_le_neg_iff]
      exact p _ hc hs i)
  simpa only [mul_neg,neg_le_neg_iff] using t

theorem upper_iff :
    upperTables b X Y R ↔ ∀ (c : L → ℝ) (f : Packet L → ℝ), Upper c f →
      1 < c b → (∑ i, c i) = 1 → (∀ i, i ≠ b → c i ≤ 0) →
      R * log (f Y) ≤ log (f X) := by
  refine ⟨fun p _ _ => upper_comparison p,?_⟩
  intro h c hc hd hb s
  apply h _ _ (elevated_upper b s (zero_lt_one.trans hd) hb)
  · rwa [mirrorCoeff,ite_eq_left rfl]
  · rw [mirror_degree,hb]
  intro i hi
  rw [mirrorCoeff,ite_eq_right hi]
  exact neg_nonpos.mpr (hc i)

omit [DecidableEq L] in
theorem lower_iff :
    lowerTables X Y R ↔ ∀ (c : L → ℝ) (f : Packet L → ℝ), Lower c f →
      (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 → log (f X) ≤ R * log (f Y) := by
  refine ⟨fun p _ _ => lower_comparison p,?_⟩
  intro h c hc hd s
  have u := value_physical s hc hd
  exact h c (value s) ⟨⟨value_nonneg u.ordinary,u.pos,u.mul,u.scalar⟩,u.add,u.channel⟩ hc hd

end OrderFamily
