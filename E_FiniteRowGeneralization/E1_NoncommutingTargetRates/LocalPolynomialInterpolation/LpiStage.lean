import LpiPlan
import LpiRaise

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
def DataTo (P : Finset T → Sq D) (g : Finset T → ℕ → Pol)
    (d l b : ℕ) (M : ℝ) : Prop :=
  (∀ s : Finset T, s.card ≤ d → Jet (P s-P ∅) b M (g s)) ∧
  ∀ s t : Finset T, t.card ≤ d → s ⊆ t → MatchJet (P s) (P t) l (g s) (g t)

def lowerNodes (t : Finset T) : Finset (Finset T) := t.powerset.erase t

omit [Fintype T] in
theorem lower_spec {t s : Finset T} :
    s ∈ lowerNodes t ↔ s ⊆ t ∧ s.card < t.card := by
  rw [lowerNodes,mem_erase,mem_powerset]
  exact ⟨fun ⟨h,e⟩ => ⟨e,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e,h⟩)⟩,
    fun ⟨e,h⟩ => ⟨fun a => by rw [a] at h; omega,e⟩⟩
variable {P : Finset T → Sq D} {g : Finset T → ℕ → MvPolynomial (D × D) ℂ}
  {d l b K : ℕ} {A M : ℝ} {t : Finset T}

omit [Fintype T] in
theorem old_jet (ho : DataTo P g d l b M) (ht : t.card ≤ d+1) (s : Finset T)
    (hs : s ∈ lowerNodes t) : Jet (P s-P ∅) b M (g s) := by
  exact ho.1 s (Nat.le_of_lt_succ (lt_of_lt_of_le (lower_spec.mp hs).2 ht))

theorem grid_compatible (hp : Grid P) (ho : DataTo P g d l b M)
    (ht : t.card ≤ d+1) (n : ℕ) (s : Finset T) (hs : s ∈ lowerNodes t)
    (r : Finset T) (hr : r ∈ lowerNodes t) :
    SeriesMove (Letter (P s-P t)) (g s) n - SeriesMove (Letter (P r-P t)) (g r) n ∈
      (DefectIdeal (P s) ⊔ DefectIdeal (P r))^l := by
  have h := Nat.le_of_lt_succ (lt_of_lt_of_le (lower_spec.mp hs).2 ht)
  have e := Nat.le_of_lt_succ (lt_of_lt_of_le (lower_spec.mp hr).2 ht)
  exact move_pair (hp.2.2.1 s r) (P t) l (g (s ∩ r)) (g s) (g r)
    (ho.2 (s ∩ r) s h inter_subset_left)
    (ho.2 (s ∩ r) r e inter_subset_right) n


end LocalPolynomialInterpolation
