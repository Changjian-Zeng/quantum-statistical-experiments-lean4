import QuantumCommon.IndexEntireFrameRatio

/-! Geometric paths supply the normalized quadratic moments by continuation
of singleton words. An attained block on the same ray then fixes all words. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m k : ℕ}

theorem index_word_single (u i : τ) (hx : ∀ j, State (X j)) (t : ℝ) :
    indexWordTraceAt (X u) X [i] t = ((weightedGeom (X u) (X i) t).trace.re : ℂ) := by
  have hp := indexMean_psd (hasMean_weightedGeom (hx u).1 (hx i).1 t)
  have he : (weightedGeom (X u) (X i) t).trace = ((weightedGeom (X u) (X i) t).trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [← he]
  simp only [indexWordTraceAt,indexWordAt,indexWord,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Matrix.mul_one,weightedGeom,indexRelative]

theorem index_word_square (u i : τ) (hx : ∀ j, State (X j)) :
    indexWordTraceAt (X u) X [i] 2 = indexWordTrace (X u) X [i,i] := by
  have h := indexRelative_pos (hx u).1 (hx i).1
  simp only [indexWordTraceAt,indexWordAt,indexWordTrace,indexWord,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Matrix.mul_one,show (2:ℝ) = 1+1 from by norm_num,
    mpow_add h,mpow_one h]

theorem indexAligned_singletons (u i : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (h : IndexAligned X Y n m) (t : ℝ) :
    indexWordTraceAt (X u) X [i] t ^ n = indexWordTraceAt (Y u) Y [i] t ^ m := by
  have hX : AnalyticOnNhd ℝ (fun s => indexWordTraceAt (X u) X [i] s ^ n) univ :=
    fun s hs => (index_word_analytic (fun j => indexRelative_pos (hx u).1 (hx j).1)
      [i] (mpow (X u) (1/2)) s hs).pow _
  have hY : AnalyticOnNhd ℝ (fun s => indexWordTraceAt (Y u) Y [i] s ^ m) univ :=
    fun s hs => (index_word_analytic (fun j => indexRelative_pos (hy u).1 (hy j).1)
      [i] (mpow (Y u) (1/2)) s hs).pow _
  refine congrFun (hX.eq_of_eventuallyEq hY (z₀ := (1/2:ℝ))
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1:ℝ)/2 < 1)) ?_)) t
  intro s hs
  let p : List (τ × Icc (0:ℝ) 1) := [(i,⟨s,Ioo_subset_Icc_self hs⟩)]
  have hx' : IndexPath X u p (weightedGeom (X u) (X i) s) := by
    rw [show p = [(i,⟨s,Ioo_subset_Icc_self hs⟩)] from rfl,IndexPath]
    exact ⟨X u,by rw [IndexPath],hasMean_weightedGeom (hx u).1 (hx i).1 s⟩
  have hy' : IndexPath Y u p (weightedGeom (Y u) (Y i) s) := by
    rw [show p = [(i,⟨s,Ioo_subset_Icc_self hs⟩)] from rfl,IndexPath]
    exact ⟨Y u,by rw [IndexPath],hasMean_weightedGeom (hy u).1 (hy i).1 s⟩
  change indexWordTraceAt (X u) X [i] s ^ n = indexWordTraceAt (Y u) Y [i] s ^ m
  rw [index_word_single u i hx,index_word_single u i hy,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,h u p hx' hy']

theorem indexAligned_squares (u : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (h : IndexAligned X Y n m) (i : τ) :
    indexWordTrace (X u) X [i,i] ^ n = indexWordTrace (Y u) Y [i,i] ^ m := by
  rw [← index_word_square u i hx,← index_word_square u i hy,indexAligned_singletons u i hx hy h]

theorem indexAligned_words [Fintype τ] (u : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (h : IndexAligned X Y n m) (hk : 0 < k) (he : indexCovered X Y (n*k) (m*k))
    (l : List τ) : indexWordTrace (X u) X l ^ n = indexWordTrace (Y u) Y l ^ m :=
  index_word_ratio u hx hy (indexAligned_squares u hx hy h) hk he l

theorem indexExchange_words [Fintype τ] (u : τ) (hx : ∀ j, State (X j)) (hy : ∀ j, State (Y j))
    (h : indexCovered X Y n m) (g : indexCovered Y X m n) (l : List τ) :
    indexWordTrace (X u) X l ^ n = indexWordTrace (Y u) Y l ^ m :=
  indexAligned_words u hx hy
    (indexAligned_of_exchange (indexState_quantum hx) (indexState_quantum hy) h g) one_pos
    (by simpa using h) l

end QuantumCommon
