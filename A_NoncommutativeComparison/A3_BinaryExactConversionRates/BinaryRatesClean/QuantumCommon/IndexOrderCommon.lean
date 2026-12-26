import QuantumCommon.OrderSourceShared
import QuantumCommon.MeanWitness

/-! A common positive lower bound on an auxiliary family gives a simultaneous
overlap witness at every row. For finite families this is exactly the existence
of a nonzero vector in every support. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 500000

variable {τ I : Type} [Fintype I] {D : τ → Sq I}

def IndexCommon (D : τ → Sq I) : Prop :=
  ∃ C : Sq I, C.PosSemidef ∧ 0 < C.trace.re ∧ ∀ i, (D i - C).PosSemidef

variable [DecidableEq I]

theorem indexCommon_range (hd : ∀ i, IsQuantumState (D i)) (h : IndexCommon D) :
    ∃ v : I → ℂ, v ≠ 0 ∧ ∀ i, v ∈ LinearMap.range (D i).mulVecLin := by
  obtain ⟨C,hc,hp,hu⟩ := h
  obtain ⟨v,hv,he,_⟩ := (positive_common_iff hc hc).mp
    ⟨_,hp,C,hc,by rw [sub_self]; exact PosSemidef.zero,
      by rw [sub_self]; exact PosSemidef.zero,rfl⟩
  exact ⟨v,hv,fun i => domain_range hc (hd i).1 (domain_of_le (hu i)) he⟩

theorem indexCommon_pair (hd : ∀ i, IsQuantumState (D i)) (h : IndexCommon D) (i j : τ) :
    D i * D j ≠ 0 := by
  obtain ⟨v,hv,he⟩ := indexCommon_range hd h
  exact shared_product_ne (hd i).1 ⟨v,hv,he i,he j⟩

theorem indexCommon_witness {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
    [DecidableEq K] {X : τ → Sq J} {Y : τ → Sq K} {n m : ℕ}
    (hd : ∀ i, IsQuantumState (D i)) (h : IndexCommon D)
    (hf : fixedBlocks X Y D n m) (i : τ) : witnessBlocks i X Y n m :=
  Or.inr ⟨I,inferInstance,inferInstance,D,hd,indexCommon_pair hd h i,hf⟩

variable [Fintype τ] [Nonempty τ]

theorem indexCommon_of_range (hd : ∀ i, IsQuantumState (D i)) {v : I → ℂ} (hv : v ≠ 0)
    (he : ∀ i, v ∈ LinearMap.range (D i).mulVecLin) : IndexCommon D := by
  choose t ht hl using fun i => exists_pos_smul_vecProj_le_of_mem_range (hd i).1 (he i) hv
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
  refine ⟨(t k : ℂ) • vecProj v,(vecProj_posSemidef v).smul (by exact_mod_cast (ht k).le),?_,?_⟩
  · rw [Matrix.trace_smul,vecProj_trace,smul_eq_mul,← Complex.ofReal_sum,← Complex.ofReal_mul,
      Complex.ofReal_re]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact mul_pos (ht k) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩)
  · intro i
    refine loewnerLE_trans ?_ (hl i)
    rw [LoewnerLE,← sub_smul,← Complex.ofReal_sub]
    exact (vecProj_posSemidef v).smul (by exact_mod_cast sub_nonneg.mpr (hk i (Finset.mem_univ i)))

theorem indexCommon_iff (hd : ∀ i, IsQuantumState (D i)) :
    IndexCommon D ↔ ∃ v : I → ℂ, v ≠ 0 ∧ ∀ i, v ∈ LinearMap.range (D i).mulVecLin :=
  ⟨indexCommon_range hd,fun ⟨_,hv,he⟩ => indexCommon_of_range hd hv he⟩

theorem indexCommon_same (hd : ∀ i, IsQuantumState (D i))
    (he : ∀ i j, LinearMap.range (D i).mulVecLin = LinearMap.range (D j).mulVecLin) :
    IndexCommon D := by
  obtain ⟨i⟩ := ‹Nonempty τ›
  have ht : 0 < (D i).trace.re := by rw [(hd i).2,Complex.one_re]; exact zero_lt_one
  obtain ⟨v,hv,hu,_⟩ := (positive_common_iff (hd i).1 (hd i).1).mp
    ⟨_,ht,D i,(hd i).1,by rw [sub_self]; exact PosSemidef.zero,
      by rw [sub_self]; exact PosSemidef.zero,rfl⟩
  exact indexCommon_of_range hd hv fun j => by rwa [he j i]

theorem indexCommon_faithful (hd : ∀ i, IsQuantumState (D i)) (hp : ∀ i, (D i).PosDef) :
    IndexCommon D := by
  have he (i : τ) : LinearMap.range (D i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hp i).isUnit)
  exact indexCommon_same hd fun i j => (he i).trans (he j).symm

end QuantumCommon
