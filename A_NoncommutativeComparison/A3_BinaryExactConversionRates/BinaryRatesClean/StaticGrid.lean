import ActualConclusion
import SphereReduction

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers CircleLimits SphereMoments
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L} {a b : ℕ}

theorem actual_input_of_static {J : Type*} {p : J → L → ℝ}
    {N M : J → ∀ W : Packet L, Sq W.D}
    (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M) (a : StaticChecks p N) :
    ActualInput p N := by
  intro W nw y x u m hm
  have b := envelope_continuous (d.data hd) W y
  have l := envelope_positive d.left (d.data hd).has.nonempty d.nn d.total d.upper W y
  apply variation_of_projection b l u hm
  rw [projection_iff_static b l (SphereMoments.envelope_scale p N W y) u hm]
  intro t ht
  by_cases h : 2 ≤ Fintype.card W.D
  · exact a W h y x u m hm t ht
  · have q : 0 < Fintype.card W.D := Fintype.card_pos
    exact static_line (by omega) u _ _

def StaticTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, RayForms.Concentrated c i →
    traceValue (RayForms.slot i) (∑ j, c j) X ^ a ≤ traceValue (RayForms.slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, RayForms.Concentrated c i) →
    ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
      CircleLaw c p N M ∧ StaticChecks p N ∧
      ∀ i, p i = degreePart c →
        traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b)

theorem actual_tests_of_static (hd : 0 < ∑ i, c i) (p : StaticTests c X Y a b) :
    ActualTests c X Y a b := by
  refine ⟨p.1, fun nc => ?_⟩
  obtain ⟨J, w, A, B, d, s, q⟩ := p.2 nc
  exact ⟨J, w, A, B, d, actual_input_of_static hd d s, q⟩

variable [DecidableEq L] {w : L → ℝ}

def StaticBranches (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        DualTests c (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        StaticTests c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem actual_checks_of_static (p : StaticBranches w X Y a b) :
    ActualChecks w X Y a b := by
  intro P dp hp c g h
  obtain ⟨pos, neg⟩ := p P hp c g h
  exact ⟨pos, fun l n e => actual_tests_of_static h.degree (neg l n e)⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def StaticGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    StaticBranches (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem actual_grid_of_static {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : StaticGrid u v hz hy k₀ a b) : ActualGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, t⟩ := p k hk kt
  exact ⟨f, d, actual_checks_of_static t⟩

theorem rate_of_static [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : StaticGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_actual hz hy hnz hny h₀ h₁ ha hb hcmp hm (actual_grid_of_static p) hr hab

end NearForms
#print axioms NearForms.actual_input_of_static
#print axioms NearForms.StaticTests
#print axioms NearForms.actual_tests_of_static
#print axioms NearForms.StaticBranches
#print axioms NearForms.actual_checks_of_static
#print axioms NearForms.StaticGrid
#print axioms NearForms.actual_grid_of_static
#print axioms NearForms.rate_of_static
