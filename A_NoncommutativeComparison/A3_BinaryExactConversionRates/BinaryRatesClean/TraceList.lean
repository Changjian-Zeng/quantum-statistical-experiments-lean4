import FullTrace
import PairedSlots
import PowerUnique
import ExteriorSpan

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv SingleSign
variable [Fintype L]

theorem Matches.powers {r : Ordinary v g} {x : X.D → ℝ} (h : Matches r X x) (k : ℕ) :
    evaluate r (words X (Option (Fin k)))
      (slotRep X (Option (Fin k)) (pathSwap (List.finRange k))) = ∑ i, (x i : ℂ)^(k+1) := by
  rw [h _ _ (Submodule.subset_span (Set.mem_range_self _)),diag_fixed,fixed_powers]

theorem Matches.unique {r : Ordinary v g} {x y : X.D → ℝ} (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (hx : Matches r X x) (hy : Matches r X y) : ∃ e : X.D ≃ X.D, ∀ i, x i = y (e i) :=
  powers_unique px py (fun n => (hx.powers n).symm.trans (hy.powers n))

theorem Matches.product {r : Ordinary v g} {x : X.D → ℝ} {y : Y.D → ℝ} {z : (X.prod Y).D → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) (pz : ∀ i, 0 < z i)
    (hx : Matches r X x) (hy : Matches r Y y) (hz : Matches r (X.prod Y) z) :
    ∃ e : (X.prod Y).D ≃ X.D × Y.D, ∀ i, z i = x (e i).1 * y (e i).2 := by
  apply powers_unique (D:=X.D × Y.D) (x:=z) (y:=fun i => x i.1 * y i.2) pz
    (fun i => mul_pos (px i.1) (py i.2))
  intro n
  refine Eq.trans (hz.powers n).symm ?_
  rw [paired_evaluate, hx.powers,hy.powers]
  simp only [Fintype.sum_prod_type,Complex.ofReal_mul,mul_pow,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem trace_list (r : Ordinary v g) (X : Packet L) [Nonempty X.D] :
    ∃ y : X.D → ℝ, (∀ i, 0 < y i) ∧ ∑ i, y i = g X ∧ Matches r X y ∧
      symRadius v g X ^ (∑ i,v i) = peak y ∧ peak y ≤ g X ∧
      g X ≤ (Fintype.card X.D : ℝ) * peak y := by
  obtain ⟨A,a,e⟩ := exterior_rows X
  obtain ⟨y,t⟩ := ordinary_roots r e (actual_newton r X a e) (read_cycles r X)
  exact ⟨y,t.pos,t.total,roots_match r t, identify_radius r t (sym_moments r X), t.estimate.2⟩

end TraceStates
#print axioms TraceStates.Matches.powers
#print axioms TraceStates.Matches.unique
#print axioms TraceStates.Matches.product
#print axioms TraceStates.trace_list
