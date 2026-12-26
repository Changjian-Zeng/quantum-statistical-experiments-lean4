import MatrixExterior
import CompatibleTop
import OrderedWeight
import ExteriorList

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms
variable {M : ∀ X : Packet L, Sq X.D} {A : ℕ → Packet L}

theorem matrix_wedge (m : Compatible M) (a : Exterior X A) (k : ℕ) :
    ∃ e : (A k).D ≃ WedgeIndex X.D k, ∀ i,
      (m.pos (A k)).1.eigenvalues i = wedgeList (m.pos X).1.eigenvalues k (e i) := by
  apply positive_powers_unique (exterior_card a k) (m.pos (A k)).eigenvalues_pos
    (wedge_positive (m.pos X).eigenvalues_pos k)
  intro n
  rw [← diagonal_trace, ← trace_eigen_power]
  exact matrix_exterior_power m a k n

theorem matrix_prefix (m : Compatible M) (a : Exterior X A) {q : ℝ} (hq : 0 < q) :
    ∃ y : Fin (Fintype.card X.D) → ℝ, (∀ i, 0 < y i) ∧ Antitone y ∧
      (∑ i, y i) = traceValue M q X ∧
      ∀ k (hk : k ≤ Fintype.card X.D), topValue M 1 (A k) ^ q = initial y k hk := by
  obtain ⟨y,p,d,t,h⟩ := ordered_weight (m.pos X).eigenvalues_pos hq
  refine ⟨y,p,d,t.trans (trace_eigen (M:=M) X (m.pos X) q).symm,?_⟩
  intro k hk
  have : Nonempty (A k).D := (exterior_inhabited a k).mpr hk
  have : Nonempty (WedgeIndex X.D k) := wedge_nonempty hk
  obtain ⟨e,f⟩ := matrix_wedge m a k
  have eq := peak_transport (y:=wedgeList (m.pos X).1.eigenvalues k) e f
  rw [top_eigen (M:=M) (A k) (m.pos (A k)), Real.rpow_one, eq, h k hk]

end ExteriorPowers
#print axioms ExteriorPowers.matrix_wedge
#print axioms ExteriorPowers.matrix_prefix
