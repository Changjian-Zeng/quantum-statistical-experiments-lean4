import PinOrdBase
import PinOrdFill

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid (OpenPowers Packet)
open SingleSign (lineTest shiftBy)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

open PinnedRates
variable {L : Type} {w : L → ℝ}

def powers (w : L → ℝ) : Option L → ℝ
  | none => 1
  | some i => w i

theorem powers_closed (hw : OpenPowers w) : ClosedPowers (powers w) := by
  rintro (_|i)
  · simp [powers]
  · exact ⟨(hw i).1,(hw i).2.1.le,(hw i).2.2⟩

def withAnchor (X : Packet (Option L)) : Packet (Option L) where
  D := X.D
  val i := match i with
    | none => associated (X.val none)
    | some j => X.val (some j)
  hp i := by
    cases i with
    | none => exact associated_pos (X.hp none)
    | some j => exact X.hp _

theorem with_sum (X Y : Packet (Option L)) :
    withAnchor (X.sum Y) = (withAnchor X).sum (withAnchor Y) := by
  unfold withAnchor Packet.sum
  congr 1
  funext i
  cases i with
  | none => exact associated_sum (X.hp none) (Y.hp none)
  | some j => rfl

theorem with_prod (X Y : Packet (Option L)) :
    withAnchor (X.prod Y) = (withAnchor X).prod (withAnchor Y) := by
  unfold withAnchor Packet.prod
  congr 1
  funext i
  cases i with
  | none => exact associated_prod (X.hp none) (Y.hp none)
  | some j => rfl

theorem with_line (w : L → ℝ) (t : ℝ) :
    withAnchor (lineTest (powers w) (fun _ => t)) = scalarPos w (exp_pos t) := by
  unfold withAnchor lineTest shiftBy Packet.one scalarPos
  congr 1
  funext i
  cases i with
  | none => exact associated_line t
  | some j =>
    change exp (-w j*t/2) • (1:Sq Unit) = exp (-w j*log (exp t)/2) • (1:Sq Unit)
    rw [log_exp]

theorem with_order (hw : OpenPowers w) {X Y : Packet (Option L)}
    (h : Through (powers w) X Y) : Dominates w (withAnchor X) (withAnchor Y) := by
  obtain ⟨Φ,hΦ⟩ := h
  exact ⟨Φ,(hΦ none).1 rfl,fun i => (hΦ (some i)).2 (hw i).2.1⟩

theorem pin_positive [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ σ : PinnedRates.Space w →+* ℝ, (∀ x, 0 ≤ σ x) →
      (∀ (c : ℝ≥0) (x), σ (c • x) = (c : ℝ) * σ x) →
      (∀ a b, Below w a b → σ a ≤ σ b) →
      ∀ x, x ≠ 0 → 0 < σ x := by
  intro inst alg σ pn sc mono x nx
  let c : ℝ≥0 := ⟨μ hw x,(μ_pos hw nx).le⟩
  have cp : 0 < c := μ_pos hw nx
  obtain ⟨X,hX⟩ := tag_surj w (c⁻¹ • x)
  have h : (X.val none).trace.re = 1 := by
    rw [← μ_tag hw,hX,μ_scale hw,NNReal.coe_inv]
    exact inv_mul_cancel₀ (μ_pos hw nx).ne'
  obtain ⟨a,_,ha,_⟩ := pinned_box_re hw X h
  have e : PinnedRates.shift w a * PinnedRates.shift w (-a) = 1 := by
    change tag w ((shiftPacket w a).prod (shiftPacket w (-a))) = 1
    rw [← tag_eq.mpr (shift_add hw _ _),add_neg_cancel]
    exact tag_eq.mpr (shift_zero hw)
  have u : 0 < σ (PinnedRates.shift w a) := by
    refine (pn _).lt_of_ne ?_
    intro z
    have bad := congrArg σ e
    rw [map_mul,← z,zero_mul,map_one] at bad
    exact zero_ne_one bad
  have t : 0 < σ (tag w X) := u.trans_le (mono _ _ (below_tag.mpr ha))
  rw [hX,sc] at t
  exact pos_of_mul_pos_right t (NNReal.coe_nonneg _)

theorem read_anchor [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ σ : PinnedRates.Space w →+* ℝ, (∀ x, 0 ≤ σ x) →
      (∀ (c : ℝ≥0) (x), σ (c • x) = (c : ℝ) * σ x) →
      (∀ a b, Below w a b → σ a ≤ σ b) →
      ClosedReading (powers w) (fun X => σ (tag w (withAnchor X))) := by
  intro inst alg σ pn sc mono
  constructor
  · intro X ne
    have : Nonempty (withAnchor X).D := ne
    exact pin_positive hw σ pn sc mono _ (tag_nonzero hw)
  · intro X Y
    rw [with_sum]
    exact map_add σ (tag w (withAnchor X)) (tag w (withAnchor Y))
  · intro X Y
    rw [with_prod]
    exact map_mul σ (tag w (withAnchor X)) (tag w (withAnchor Y))
  · intro t
    let c : ℝ≥0 := ⟨exp t,(exp_pos t).le⟩
    have cp : 0 < c := exp_pos t
    rw [with_line]
    change σ (tag w (scalarPos w (NNReal.coe_pos.mpr cp))) = _
    rw [← smul_unit hw cp,sc,map_one,mul_one]
    rfl
  · intro X Y h
    exact fill_mono hw σ pn sc mono (with_order hw h)

end PinOrd
#print axioms PinOrd.powers
#print axioms PinOrd.powers_closed
#print axioms PinOrd.withAnchor
#print axioms PinOrd.with_sum
#print axioms PinOrd.with_prod
#print axioms PinOrd.with_line
#print axioms PinOrd.with_order
#print axioms PinOrd.pin_positive
#print axioms PinOrd.read_anchor
