import MomentForm
import CenterCycle
import RootUnique

noncomputable section
namespace SingleSign
open Polynomial Matrix QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {c : ℕ → ℂ} {E : Polynomial ℂ}

def CycleValues (c : ℕ → ℂ) : Prop :=
  ∀ d N : ℕ, ∃ τ : Equiv.Perm (Option (Fin N × Fin d)) → ℂ, CycleState τ ∧
    ∀ l : List (Fin N × Fin d), l.Nodup → τ (pathSwap l) = c (l.length+1)

theorem CycleValues.first (h : CycleValues c) : c 1 = 1 := by
  obtain ⟨τ,s,p⟩ := h 1 1
  exact (p [] List.nodup_nil).symm.trans s.one

theorem from_unitaries
    (h : ∀ d N : ℕ, ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
      (U : Equiv.Perm (Option (Fin N × Fin d)) →* Sq H) (A : Sq H),
      (∀ g, (U g)ᴴ * U g = 1) ∧ A.PosSemidef ∧ A.trace = 1 ∧
        ∀ l : List (Fin N × Fin d), l.Nodup → (A * U (pathSwap l)).trace = c (l.length+1)) :
    CycleValues c := by
  intro d N
  obtain ⟨H,fh,dh,U,A,hu,ha,ht,step⟩ := h d N
  exact ⟨_,CycleState.of_unitary U hu ha ht,step⟩

structure ParameterList (E : Polynomial ℂ) (c : ℕ → ℂ) {D : Type} [Fintype D]
    (x : D → ℝ) : Prop where
  positive : ∀ i, 0 < x i
  total : ∑ i, x i = 1
  expansion : E = ∏ i, (1 + C (x i : ℂ) * X)
  moment : ∀ n : ℕ, c (n+1) = ∑ i, (x i : ℂ)^(n+1)

theorem recover_list (he : E.coeff 0 = 1) (h : NewtonData E c) (hc : CycleValues c) :
    ∃ x : Fin E.natDegree → ℝ, ParameterList E c x := by
  obtain ⟨x,hx,prod,m⟩ := positive_factors he h (cycle_positive_of_state hc)
  refine ⟨x,hx,?_,prod,m⟩
  have a := (m 0).symm.trans hc.first
  apply Complex.ofReal_injective
  simpa using a

theorem ParameterList.unique {D F : Type} [Fintype D] [Fintype F]
    {x : D → ℝ} {y : F → ℝ} (a : ParameterList E c x) (b : ParameterList E c y) :
    ∃ e : D ≃ F, ∀ i, x i = y (e i) :=
  parameters_unique a.positive b.positive (a.expansion.symm.trans b.expansion)

theorem recover_on (D : Type) [Fintype D] (hd : E.natDegree = Fintype.card D)
    (he : E.coeff 0 = 1) (h : NewtonData E c) (hc : CycleValues c) :
    ∃ x : D → ℝ, ParameterList E c x := by
  obtain ⟨x,m⟩ := recover_list he h hc
  let e := (Fintype.equivFin D).trans (finCongr hd.symm)
  refine ⟨fun i => x (e i),fun i => m.positive _,(e.sum_comp x).trans m.total,
    m.expansion.trans ?_,fun n => (m.moment n).trans ?_⟩
  · exact (e.prod_comp (fun i => 1 + C (x i : ℂ) * X)).symm
  · exact (e.sum_comp (fun i => (x i : ℂ)^(n+1))).symm

end SingleSign
#print axioms SingleSign.CycleValues
#print axioms SingleSign.CycleValues.first
#print axioms SingleSign.from_unitaries
#print axioms SingleSign.ParameterList
#print axioms SingleSign.recover_list
#print axioms SingleSign.ParameterList.unique
#print axioms SingleSign.recover_on
