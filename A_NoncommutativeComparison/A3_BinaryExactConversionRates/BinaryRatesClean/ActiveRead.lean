import SubsetGrid
import WeightCases

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable {X Y : Packet L} {p : ℝ → ℝ → Prop}

def ActiveTest (w : L → ℝ) (X Y : Packet L) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ (P : L → Prop), (∃ i, P i) → Few w P →
    ∀ [Fintype {i // P i}] [DecidableEq {i // P i}]
      (g : Packet {i // P i} → ℝ), Reading (selected w P) g →
      let a := coeff (selected w P) g
      (∀ i, 0 < a i) → (∑ i, a i) = 1 →
      (PositiveWeights (selected w P) a ∨ ∃ j, NegativeWeights (selected w P) a j) →
      p (g (trim P X)) (g (trim P Y))

theorem active_iff [Finite L] (hw : OpenPowers w) :
    ActiveTest w X Y p ↔ CheckFamily w X Y p := by
  constructor
  · classical
    let _ := Fintype.ofFinite L
    intro h f r
    obtain ⟨P,ne,few,g,rg,e,pos⟩ := positive_support hw r
    have rg' : Reading (selected w P) g := rg
    have ht := selected_open hw P
    rw [e X,e Y]
    exact h P ne few g rg' pos (coeff_sum ht rg') (weight_cases ht rg' pos)
  · intro h P _ _ _ _ g rg _ _ _ _
    exact check_restrict h P g rg

theorem active_large [Finite L] [Nonempty Y.D] (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    ActiveTest w X Y (fun a b => a ≤ b) ↔ ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η :=
  (active_iff hw).trans ((check_iff hw).trans (subset_grid_iff hw wp))

open WordFixed
variable {G : Type} [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {k₀ a b : ℕ}

def ActiveGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hb : ∀ i, IsQuantumState (B i))
    (k₀ : ℕ) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ActiveTest (powerAt k)
    (chartPacket u hz hk) (chartPacket v hb hk) p

variable {u : Charts Z} {v : Charts B} {hz : ∀ i, IsQuantumState (Z i)}
    {hb : ∀ i, IsQuantumState (B i)}

theorem active_blocks :
    ActiveGrid u v hz hb k₀ (fun x y => x ^ a ≤ y ^ b) ↔ BlockReadings u v hz hb a b k₀ := by
  unfold ActiveGrid BlockReadings
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => ?_
  let _ := slots_finite hk
  exact active_iff (slots_open hk)

theorem active_power :
    ActiveGrid u v hz hb k₀ (fun x y => x ≤ y ^ R) ↔ PowerReadings u v hz hb R k₀ := by
  unfold ActiveGrid PowerReadings
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => ?_
  let _ := slots_finite hk
  exact active_iff (slots_open hk)

theorem rate_of_active [Nonempty G] (hnz : Z 0 * Z 1 ≠ 0) (hnb : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z B R) (hm : HasMeet B)
    (h : ActiveGrid u v hz hb k₀ (fun x y => x ≤ y ^ R)) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r :=
  rate_from_power hz hb hnz hnb h₀ h₁ sq hm (active_power.mp h) hr lt

end SingleSign
#print axioms SingleSign.ActiveTest
#print axioms SingleSign.active_iff
#print axioms SingleSign.active_large
#print axioms SingleSign.ActiveGrid
#print axioms SingleSign.active_blocks
#print axioms SingleSign.active_power
#print axioms SingleSign.rate_of_active
