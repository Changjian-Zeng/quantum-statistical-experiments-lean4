import NcCostBase

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

def Decomp (M : ℝ) (A : Super m D I O) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (a : ι → Atom m D I O),
    (∑ i, c i • AtomMat (a i)) = A ∧ (∑ i, ‖c i‖ * AtomWeight M (a i)) = r

scoped notation "Nu" => (fun {m : ℕ} {D I O : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] (M : ℝ) (A : Super m D I O) =>
  sInf (Set.ofPred (Decomp M A)))

variable {M : ℝ} {A : Super m D I O} {r : ℝ}

theorem decomp_nonneg (h : 1 ≤ M) (hr : Decomp M A r) : 0 ≤ r := by
  obtain ⟨ι,_,c,a,_,rfl⟩ := hr
  exact sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (zero_le_one.trans (atom_weight_ge h _))

theorem nu_le (h : 1 ≤ M) (hr : Decomp M A r) : Nu M A ≤ r :=
  csInf_le (s := {q | Decomp M A q}) ⟨0,fun _ hq => decomp_nonneg h hq⟩ hr

theorem nu_le_decomp (h : 1 ≤ M) {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Atom m D I O) :
    Nu M (∑ i, c i • AtomMat (a i)) ≤ ∑ i, ‖c i‖ * AtomWeight M (a i) :=
  nu_le h ⟨ι,inferInstance,c,a,rfl,rfl⟩

theorem nu_atom_le (h : 1 ≤ M) (a : Atom m D I O) :
    Nu M (AtomMat a) ≤ AtomWeight M a := by
  simpa using nu_le_decomp h (fun _ : Unit => (1:ℂ)) (fun _ => a)

end NoncommutingTargetRates
