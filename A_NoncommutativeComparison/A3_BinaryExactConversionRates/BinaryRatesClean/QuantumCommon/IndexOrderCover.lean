import QuantumCommon.IndexOrderCoverMass

/-! Local conversion on all members of a finite cover is equivalent to one
channel returning one auxiliary with common support on every member.
The label set itself need not be finite. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {τ E I J : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ} {R : E → Set τ}

theorem indexAcross_assemble (hc : ∀ i, ∃ e, i ∈ R e)
    (h : ∀ e, indexCovered (fun i : R e => X i.val) (fun i : R e => Y i.val) n m) :
    indexAcross R X Y n m := by
  classical
  choose K f d P hp ht hu hs hf using fun e => indexOrder_local (R e) (h e)
  let : ∀ e, Fintype (K e) := f
  let : ∀ e, DecidableEq (K e) := d
  let B := fun i => blockDiagonal' (fun k => P k i)
  have hb (i : τ) : (B i).trace.re ∈ Set.Ioc (0:ℝ) (Fintype.card E) := by
    obtain ⟨e,he⟩ := hc i
    exact indexOrder_total (fun k => P k i) (fun k => hp k i) (fun k => ht k i)
      ⟨e,hu e i he⟩
  let z := fun i => ((((B i).trace.re)⁻¹:ℝ):ℂ)
  refine Or.inr ⟨Σ e, K e,inferInstance,inferInstance,fun i => z i • B i,
    ?_,?_,indexOrder_sum_fixed P hf z⟩
  · exact fun i => indexOrder_mass (fun k => P k i) (fun k => hp k i) (hb i).1
  · exact fun e => indexOrder_slot P hp hb e (R e) (hs e)

theorem indexAcross_iff (hc : ∀ i, ∃ e, i ∈ R e) :
    indexAcross R X Y n m ↔
      ∀ e, indexCovered (fun i : R e => X i.val) (fun i : R e => Y i.val) n m :=
  ⟨indexAcross_restrict,indexAcross_assemble hc⟩

end QuantumCommon
