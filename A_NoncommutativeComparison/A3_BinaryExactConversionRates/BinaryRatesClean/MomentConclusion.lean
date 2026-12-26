import SurfaceTransfer
import SphereReduction

noncomputable section
namespace SphereMoments
open CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

def SurfaceChecks {L : Type} [Fintype L] {J : Type*} (p : J → L → ℝ)
    (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ W : Packet L, 2 ≤ Fintype.card W.D → ∀ (y : L → ℝ) (x : W.D → ℂ),
    star x ⬝ᵥ x = 1 → ∀ m, 0 < m → ∀ t : ℝ, 0 < t →
      SurfaceApprox (pulled (envelope p N W y) x t) x m

theorem static_of_checks {L : Type} [Fintype L] {J : Type*} {c : L → ℝ} {p : J → L → ℝ}
    {N M : J → ∀ W : Packet L, Sq W.D} (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : SurfaceChecks p N) : StaticChecks p N := by
  intro W dim y x u m hm t ht
  have : Nonempty W.D := Fintype.card_pos_iff.mp (by omega)
  have b := envelope_continuous (d.data hd) W y
  have l := envelope_positive d.left (d.data hd).has.nonempty d.nn d.total d.upper W y
  exact static_of_surface (pulled_cont b x t)
    (pulled_pos (envelope_scale p N W y) l u t) u hm (a W dim y x u m hm t ht)

def MomentDirection {L : Type} [Fintype L] (c : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
    CircleLaw c p N M ∧ SurfaceChecks p N ∧
    ∀ i, p i = degreePart c →
      traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b

def MomentChecks {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        PositiveChecks c g (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        MomentDirection c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def MomentGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    MomentChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem split_grid_of_moment {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : MomentGrid u v hz hy k₀ a b) : SplitGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, ?_⟩
  intro P dp hp c g r
  obtain ⟨pos,neg⟩ := checks P hp c g r
  refine ⟨pos,?_⟩
  intro l hl ex
  obtain ⟨J,p,N,M,law,a,h⟩ := neg l hl ex
  exact ⟨J,p,N,M,law,sphere_of_static r.degree law (static_of_checks r.degree law a),h⟩

theorem rate_of_moment_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : MomentGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_split_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (split_grid_of_moment p) hr hab



end SphereMoments
#print axioms SphereMoments.SurfaceChecks
#print axioms SphereMoments.static_of_checks
#print axioms SphereMoments.MomentDirection
#print axioms SphereMoments.MomentChecks
#print axioms SphereMoments.MomentGrid
#print axioms SphereMoments.split_grid_of_moment
#print axioms SphereMoments.rate_of_moment_grid
