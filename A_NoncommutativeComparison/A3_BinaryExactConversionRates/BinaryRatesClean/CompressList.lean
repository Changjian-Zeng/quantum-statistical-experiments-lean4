import BlockPower
import CompressionPower
import WedgeCard

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable [Fintype L] {r : Ordinary v g} {x : X.D → ℝ} {y : Y.D → ℝ}

theorem compress_list (m : Matches r X x) (hx : ∀ i, 0 < x i)
    {T : Matrix (words X α).D Y.D ℂ} {P : Sq (words X α).D}
    (t : Links (words X α) Y T) (i : Tᴴ*T=1) (p : T*Tᴴ=P) (s : P ∈ SlotSpan X α)
    (b : Matches r Y y) (hy : ∀ i, 0 < y i) :
    ∃ (U : Sq Y.D) (e : Equiv.Perm Y.D), Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      Tᴴ * diagPower X (fun j => (x j : ℂ)) α * T =
        U * diagonal (fun j => (y (e j) : ℂ)) * Uᴴ := by
  obtain ⟨z,pz,⟨U,a,c,d⟩,q⟩ := compression_power i p (weight_positive X hx α)
  obtain ⟨e,h⟩ := powers_unique pz hy (fun n =>
    (q n).symm.trans ((block_powers m hx t i p s n).symm.trans (b.powers n)))
  refine ⟨U,e,a,c,?_⟩
  simpa only [h] using d

omit [Fintype L] in
theorem exterior_inhabited {A : ℕ → Packet L} (h : Exterior X A) (k : ℕ) :
    Nonempty (A k).D ↔ k ≤ Fintype.card X.D := by
  rw [← Fintype.card_pos_iff,exterior_card h,Fintype.card_pos_iff]
  refine ⟨?_,wedge_nonempty⟩
  rintro ⟨s⟩
  exact s.property ▸ Finset.card_le_univ s.val

end ExteriorPowers
#print axioms ExteriorPowers.compress_list
#print axioms ExteriorPowers.exterior_inhabited
