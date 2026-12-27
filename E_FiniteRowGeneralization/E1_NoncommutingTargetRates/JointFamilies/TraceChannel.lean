import QuantumCommon.MeanFrameDistanceBase

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Sq I}

/-- The same channel is used on the two input states. -/
theorem row_channel_distance (T : CPTPMap I J) (ha : IsQuantumState A)
    (hb : IsQuantumState B) :
    traceDist (T.apply A) (T.apply B) (T.apply_posSemidef ha.1).1
        (T.apply_posSemidef hb.1).1 ≤ traceDist A B ha.1.1 hb.1.1 := by
  have ht := ha.2.trans hb.2.symm
  obtain ⟨P,N,hp,hn,e,ep,_⟩ := dist_exact ha.1.1 hb.1.1 ht
  obtain ⟨E,he,_,opt⟩ := frame_trace_optimum (T.apply_posSemidef ha.1).1
    (T.apply_posSemidef hb.1).1 (by rw [T.apply_trace,T.apply_trace,ht])
  rw [← opt,← T.apply_sub,e,T.apply_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]
  have up := (frame_trace_test (T.apply_posSemidef hp) he).2
  rw [T.apply_trace,ep] at up
  exact (sub_le_self _ (frame_trace_test (T.apply_posSemidef hn) he).1).trans up

/-- A coordinate event changes in probability by at most the half trace distance. -/
theorem row_event_distance (ha : IsQuantumState A) (hb : IsQuantumState B) (u : I) :
    |(A u u).re - (B u u).re| ≤ traceDist A B ha.1.1 hb.1.1 := by
  have bound {M : Sq I} (hm : M.PosSemidef) :
      0 ≤ (M u u).re ∧ (M u u).re ≤ M.trace.re := by
    have f (i : I) : 0 ≤ (M i i).re := (Complex.nonneg_iff.mp hm.diag_nonneg).1
    refine ⟨f u, ?_⟩
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (f := fun i => (M i i).re) (fun i _ => f i)
      (Finset.mem_univ u)
  obtain ⟨P,N,hp,hn,e,ep,en⟩ := dist_exact ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
  have he := congrArg (fun M : Sq I => (M u u).re) e
  simp only [Matrix.sub_apply, Complex.sub_re] at he
  rw [he,abs_le]
  obtain ⟨p,a⟩ := bound hp
  obtain ⟨n,b⟩ := bound hn
  constructor <;> linarith

end QuantumCommon
