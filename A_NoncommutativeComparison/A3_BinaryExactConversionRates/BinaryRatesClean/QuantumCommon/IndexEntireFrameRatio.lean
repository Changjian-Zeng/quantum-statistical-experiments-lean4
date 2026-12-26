import QuantumCommon.IndexEntireFrameRigidity

/-! Ordered moments at an arbitrary rational block ratio. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m k : ℕ}

theorem index_word_block_at [Fintype τ] (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h₂ : ∀ i, indexWordTrace (X u) X [i,i] ^ n = indexWordTrace (Y u) Y [i,i] ^ m)
    (h : indexCovered X Y n m) (l : List τ) (t : ℝ) :
    indexWordTraceAt (X u) X l t ^ n = indexWordTraceAt (Y u) Y l t ^ m := by
  let _ : Nonempty τ := ⟨u⟩
  have hX (i : τ) := (hx i).1
  have hY (i : τ) := (hy i).1
  obtain ⟨K,f,d,D,hd,he⟩ := (indexCovered_iff_faithful
    (fun i => ⟨(hX i).posSemidef,(hx i).2⟩) (indexState_supported hx)
    (fun i => ⟨(hY i).posSemidef,(hy i).2⟩)).mp h
  rw [← index_word_power_at u hX,← index_word_power_at u hY]
  apply index_word_relative_at (X := fun i => tensorPowerMat (X i) n)
    (Y := fun i => tensorPowerMat (Y i) m) u (fun i => tensorPowerMat_posDef (hX i) n)
    (fun i => tensorPowerMat_posDef (hY i) m) hd _ he l t
  intro i
  rw [index_word_power u hX,index_word_power u hY,h₂]

theorem index_word_ratio [Fintype τ] (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h₂ : ∀ i, indexWordTrace (X u) X [i,i] ^ n = indexWordTrace (Y u) Y [i,i] ^ m)
    (hk : 0 < k) (h : indexCovered X Y (n*k) (m*k)) (l : List τ) :
    indexWordTrace (X u) X l ^ n = indexWordTrace (Y u) Y l ^ m := by
  have hX : AnalyticOnNhd ℝ (fun t => indexWordTraceAt (X u) X l t ^ n) univ :=
    fun t ht => (index_word_analytic (fun i => indexRelative_pos (hx u).1 (hx i).1)
      l (mpow (X u) (1/2)) t ht).pow _
  have hY : AnalyticOnNhd ℝ (fun t => indexWordTraceAt (Y u) Y l t ^ m) univ :=
    fun t ht => (index_word_analytic (fun i => indexRelative_pos (hy u).1 (hy i).1)
      l (mpow (Y u) (1/2)) t ht).pow _
  have he := index_analytic_root hX hY (by rw [indexWordTraceAt_zero u hx,one_pow])
    (by rw [indexWordTraceAt_zero u hy,one_pow]) hk (fun t => by
      rw [← pow_mul,← pow_mul]
      exact index_word_block_at u hx hy (fun i => by rw [pow_mul,pow_mul,h₂]) h l t)
  simpa only [indexWordTraceAt_one u (fun i => (hx i).1),
    indexWordTraceAt_one u (fun i => (hy i).1)] using congrFun he 1

end QuantumCommon
