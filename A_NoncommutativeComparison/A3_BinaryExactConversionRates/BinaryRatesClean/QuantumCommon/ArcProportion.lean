import QuantumCommon.ArcDirection
import QuantumCommon.ArcSlackRates

/-! The oriented commutator scales with reciprocal rate suprema, including
triples selected from experiments with other, possibly singular, rows. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Fin 3 → Sq ι} {W : Fin 3 → Sq κ} {r : ℝ}
    {F G : ℕ → ℕ → Prop}

omit [DecidableEq ι] in
theorem arcTurn_transpose_state (hv : ∀ i, State (V i)) :
    ∀ i, IsQuantumState (V i)ᵀ := fun i =>
  ⟨(hv i).1.posSemidef.transpose,by rw [trace_transpose,(hv i).2]⟩

theorem arcTurn_scale (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i))
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered V W n m)
    (hg : ∀ n m, G n m → indexCovered W V n m)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    arcTurn V = r * arcTurn W := by
  obtain ⟨x,b,c,h,g,e⟩ := arcTurn_scores hv
  obtain ⟨y,d,f,s,t,u⟩ := arcTurn_scores hw
  have a := arcSlackRates (indexState_quantum hv) (indexState_quantum hw) h s hr hf hg hl hk
  have z := arcSlackRates (arcTurn_transpose_state hv) (arcTurn_transpose_state hw) g t hr
    (fun n m i => Consumer.mirrorCovered (hf n m i))
    (fun n m i => Consumer.mirrorCovered (hg n m i)) hl hk
  rw [← e, ← u]
  linarith only [a.2,z.2]

theorem arcTwist_scale (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i))
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered V W n m)
    (hg : ∀ n m, G n m → indexCovered W V n m)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    arcTwist (V 0) (V 1) (V 2) = (r:ℂ) * arcTwist (W 0) (W 1) (W 2) := by
  apply mul_left_cancel₀ (show Complex.I / 2 ≠ 0 by exact div_ne_zero Complex.I_ne_zero two_ne_zero)
  rw [← arcTurn_real hv, mul_left_comm, ← arcTurn_real hw,
    arcTurn_scale hv hw hr hf hg hl hk, Complex.ofReal_mul]

theorem arcTwist_rows {τ : Type} {X : τ → Sq ι} {Y : τ → Sq κ}
    (e : Fin 3 → τ) (hv : ∀ i, State (X (e i))) (hw : ∀ i, State (Y (e i)))
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered X Y n m)
    (hg : ∀ n m, G n m → indexCovered Y X n m)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    arcTwist (X (e 0)) (X (e 1)) (X (e 2)) =
      (r:ℂ) * arcTwist (Y (e 0)) (Y (e 1)) (Y (e 2)) :=
  arcTwist_scale (V := fun i => X (e i)) (W := fun i => Y (e i)) hv hw hr
    (fun n m i => indexCovered_subfamily e (hf n m i))
    (fun n m i => indexCovered_subfamily e (hg n m i)) hl hk

end QuantumCommon
