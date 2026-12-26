import ActualMoments
import CharacterUnique
import FixedMoment
import DiagonalSlot
import SlotSpan

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv
variable [Fintype L] {α : Type} [Fintype α] [DecidableEq α]

def Matches (r : Ordinary v g) (X : Packet L) (y : X.D → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (P : Sq (words X α).D), P ∈ SlotSpan X α →
    evaluate r (words X α) P = (diagPower X (fun i => (y i : ℂ)) α * P).trace

theorem fixed_scale {D : Type} [Fintype D] (p : D → ℂ) (z : ℂ) (π : Perm α) :
    fixedSum (fun i => p i / z) π = fixedSum p π / z^(Fintype.card α) := by
  unfold fixedSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  split <;> simp

theorem roots_match (r : Ordinary v g) [Nonempty X.D] {A : ℕ → Packet L} {y : X.D → ℝ}
    (a : RootValues g X A (moment (characterOf r X)) y) : Matches r X y := by
  let p := fun i => (y i : ℂ) / (g X : ℂ)
  have hz := Complex.ofReal_ne_zero.mpr (r.pos X ‹_›).ne'
  have hp : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div,← Complex.ofReal_sum,a.total,div_self hz]
  have m (n : ℕ) : moment (characterOf r X) (n+1) =
      moment (productCharacter p hp) (n+1) := by
    rw [fixed_moment]
    unfold p
    simp only [div_pow,← Finset.sum_div,← diagonal_trace,a.moment]
    rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  intro α _ _ P h
  apply slot_span _ h
  intro π
  rw [diag_fixed]
  have t := character_unique _ _ m π
  change evaluate r (words X α) (slotRep X α π) / (g (words X α) : ℂ) =
    fixedSum (fun i => (y i : ℂ) / (g X : ℂ)) π at t
  rw [words_value r,Complex.ofReal_pow,fixed_scale] at t
  exact (div_left_inj₀ (pow_ne_zero _ hz)).mp t

theorem matches_projection (r : Ordinary v g) {y : X.D → ℝ} (a : Matches r X y)
    {P : Sq (words X α).D} (hp : P ∈ SlotSpan X α) (hs : P.IsHermitian) (hi : P*P=P) :
    ∃ (Y : Packet L) (U : Matrix (words X α).D Y.D ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ Links (words X α) Y U ∧
      (g Y : ℂ) = (diagPower X (fun i => (y i : ℂ)) α * P).trace := by
  obtain ⟨Y,U,i,p,t⟩ := projection_frame hs hi (slot_commute hp)
  exact ⟨Y,U,i,p,t,(evaluate_frame r t i p).symm.trans (a _ _ hp)⟩

end TraceStates
#print axioms TraceStates.Matches
#print axioms TraceStates.fixed_scale
#print axioms TraceStates.roots_match
#print axioms TraceStates.matches_projection
