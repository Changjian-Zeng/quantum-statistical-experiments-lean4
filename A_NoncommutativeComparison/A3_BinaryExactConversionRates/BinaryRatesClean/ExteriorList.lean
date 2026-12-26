import CompressList
import WedgePeak
import SortedIndex
import PrefixDistance

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable [Fintype L] {r : Ordinary v g} {x : X.D → ℝ} {A : ℕ → Packet L}

theorem exterior_list (m : Matches r X x) (hx : ∀ i, 0 < x i) (a : Exterior X A)
    (k : ℕ) {z : (A k).D → ℝ} (b : Matches r (A k) z) (hz : ∀ i, 0 < z i) :
    ∃ e : (A k).D ≃ WedgeIndex X.D k, ∀ j, z j = wedgeList x k (e j) := by
  obtain ⟨T,i,p,t⟩ := a k
  refine positive_powers_unique (exterior_card a k) hz (wedge_positive hx k) ?_
  intro n
  exact (b.powers n).symm.trans ((block_powers m hx t i p (alt_span X k) n).trans
    (wedge_power X x k n))

theorem exterior_prefix (m : Matches r X x) (hx : ∀ i, 0 < x i) (a : Exterior X A)
    (e : Fin (Fintype.card X.D) ≃ X.D) (h : Antitone (fun i => x (e i)))
    (k : ℕ) (hk : k ≤ Fintype.card X.D) :
    symRadius v g (A k) ^ (∑ l, v l) = initial (fun i => x (e i)) k hk := by
  have : Nonempty (A k).D := (exterior_inhabited a k).mpr hk
  have : Nonempty (WedgeIndex X.D k) := wedge_nonempty hk
  obtain ⟨z,pz,_,b,top,_⟩ := trace_list r (A k)
  obtain ⟨f,hf⟩ := exterior_list m hx a k b pz
  exact top.trans ((peak_transport f hf).trans (wedge_peak hx e h hk))

theorem ordered_prefix (r : Ordinary v g) (X : Packet L) [Nonempty X.D] :
    ∃ (A : ℕ → Packet L) (x : Fin (Fintype.card X.D) → ℝ),
      Exterior X A ∧ (∀ i, 0 < x i) ∧ Antitone x ∧ (∑ i, x i) = g X ∧
      ∀ k (h : k ≤ Fintype.card X.D), symRadius v g (A k) ^ (∑ l, v l) = initial x k h := by
  obtain ⟨A,a,_⟩ := exterior_rows X
  obtain ⟨x,hx,t,m,_⟩ := trace_list r X
  obtain ⟨e,h⟩ := sorted_index x
  exact ⟨A,_,a,fun i => hx (e i),h,(e.sum_comp x).trans t,exterior_prefix m hx a e h⟩

end ExteriorPowers
#print axioms ExteriorPowers.exterior_list
#print axioms ExteriorPowers.exterior_prefix
#print axioms ExteriorPowers.ordered_prefix
