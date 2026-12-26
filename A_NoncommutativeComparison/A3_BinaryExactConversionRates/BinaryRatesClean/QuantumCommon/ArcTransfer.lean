import QuantumCommon.ArcInput
import QuantumCommon.ArcSlackClip
import QuantumCommon.ArcSlackParallel

/-! From subunital order tests to trace powers via invariant compressions. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Sq I} {N : Sq J} {p D : ℝ} {S : StarSubalgebra ℂ (Sq I)}
    {R : StarSubalgebra ℂ (Sq J)} {X : τ → Sq I} {Y : τ → Sq J}

/-- Only the order estimate at the specified data is needed. -/
def ArcOrder (p : ℝ) (X : τ → Sq I) (Y : τ → Sq J) (M : Sq I) (N : Sq J) : Prop :=
  ∀ (T : CPMap I J) (d : ℝ), 0 < d → ((d:ℂ) • (1:Sq J) - T.apply 1).PosSemidef →
    (∀ i, (Y i - T.apply (X i)).PosSemidef) →
      (((d^(1-1/p):ℝ):ℂ) • N - T.apply M).PosSemidef

/-- A decomposition of the output adapted to a particular input projection. -/
def ArcDecomposition {E : Type} [Fintype E] (R : StarSubalgebra ℂ (Sq J))
    (B : Sq J) (Q : E → Sq J) : Prop :=
  Fintype.card E ≤ finrank ℂ R ∧ (∑ i, Q i) = 1 ∧ ∀ i, (Q i).IsHermitian ∧
  Q i * Q i = Q i ∧ (Q i).PosSemidef ∧ (1 - Q i).PosSemidef ∧
  (∀ A ∈ R, Commute (Q i) A) ∧ 0 < (Q i).trace.re ∧ ∃ t : ℝ, 0 ≤ t ∧
  t * (Q i).trace.re ≤ (finrank ℂ R:ℝ) * B.trace.re ∧
  (Q i * ((t:ℂ) • 1 - B) * Q i).PosSemidef

theorem arcTransfer [Nonempty I] (T : CPTPMap I J) (ht : ∀ i, T.apply (X i) = Y i)
    (hx : ∀ i, (X i).PosSemidef) (hs : ∀ i, X i ∈ S) (hr : ∀ i, Y i ∈ R)
    (hm : M.PosSemidef) (hm' : M ∈ S) (hn : N.PosSemidef)
    (hp : 1 ≤ p) (hd : 1 ≤ D) (hc : (finrank ℂ S:ℝ) ≤ D) (hc' : (finrank ℂ R:ℝ) ≤ D)
    (hg : ArcOrder p X Y M N)
    (hsplit : ∀ P : Sq I, P.PosSemidef →
      ∃ (E : Type) (_ : Fintype E) (Q : E → Sq J), ArcDecomposition R (T.apply P) Q) :
    arcSlackNorm M p ≤ D^4 * arcSlackNorm N p := by
  obtain ⟨P,hP,he,hpos,hcomm,ha,hlo⟩ := arcPick_input hm hm' hp hd hc
  obtain ⟨E,f,Q,hcard,hu,hq⟩ := hsplit P hpos
  have hpp := zero_lt_one.trans_le hp
  have hpow : 1-1/p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff₀ hpp).mpr (by simpa)),sub_le_self _ (by positivity)⟩
  let Z := T.apply (P*M*P)
  refine arcSlackHolder (ι := E) (b := fun i => (Q i).trace.re)
    (x := fun i => (Q i * Z).trace.re) (y := fun i => (Q i * N).trace.re)
    hpow ha (fun i => (hq i).2.2.2.2.2.1) hd ((Nat.cast_le.mpr hcard).trans hc')
    (arcSlackNorm_nonneg hn p) ?_ ?_ ?_
  · intro i
    exact arcSlackHolder_matrix hp hn (hq i).2.2.1 (hq i).2.2.2.1
  · intro i
    obtain ⟨hQ,hj,_,_,hk,hb,t,ht',hl,hl'⟩ := hq i
    rw [T.apply_trace] at hl
    have hd' := zero_lt_one.trans_le hd
    have hle := (le_div_iff₀ hb).mpr (hl.trans (mul_le_mul_of_nonneg_right hc' ha.le))
    apply arcSlackClip_trace T hP hQ hj
    exact hg _ _ (by positivity) (arcSlackClip_one T hP he hQ hj ht' hle hl')
      (fun j => arcSlackClip_row T hP he hQ hj (hx j) (hcomm _ (hs j)) (hk _ (hr j)) (ht j))
  · rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,hu,Matrix.one_mul]
    unfold Z
    rw [T.apply_trace,trace_mul_cycle,he]
    exact hlo

end QuantumCommon
