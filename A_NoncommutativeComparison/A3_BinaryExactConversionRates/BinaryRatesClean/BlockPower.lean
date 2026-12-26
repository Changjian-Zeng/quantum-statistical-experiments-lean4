import BlockRead
import WeightCommute
import CyclePower

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable [Fintype L] {r : Ordinary v g} {x : X.D → ℝ}

theorem image_hermitian {D E : Type} [Fintype D] [Fintype E]
    {T : Matrix D E ℂ} {P H : Sq D} (p : T*Tᴴ=P) (h : H.IsHermitian)
    (c : H*P=P*H) : (P*H).IsHermitian := by
  have hp : Pᴴ = P := by rw [← p,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Matrix.IsHermitian,conjTranspose_mul,h.eq,hp,c]

theorem block_powers (m : Matches r X x) (hx : ∀ i, 0 < x i)
    {T : Matrix (words X α).D Y.D ℂ} {P : Sq (words X α).D}
    (t : Links (words X α) Y T) (i : Tᴴ*T=1) (p : T*Tᴴ=P) (s : P ∈ SlotSpan X α)
    (n : ℕ) :
    evaluate r (words Y (Option (Fin n))) (slotRep Y _ (pathSwap (List.finRange n))) =
      ((P * diagPower X (fun j => (x j : ℂ)) α)^(n+1)).trace := by
  have h := image_hermitian p (weight_positive X hx α).1 (weight_commute X _ s)
  rw [block_read m t i p s]
  exact cycle_power (words X α) h n

end ExteriorPowers
#print axioms ExteriorPowers.image_hermitian
#print axioms ExteriorPowers.block_powers
