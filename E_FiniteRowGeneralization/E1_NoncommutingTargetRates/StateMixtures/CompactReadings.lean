import LimitTests
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace StateMixtures
open scoped ENNReal

variable {E D K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty E]

/-- An increasing open cover has a common source index. -/
theorem common_index (x : E → K → ℝ≥0∞) (v : K → ℝ≥0∞)
    (cx : ∀ e, Continuous (x e)) (cv : Continuous v)
    (dir : Directed (· ≤ ·) x)
    (h : ∀ k, ∃ e, v k < x e k) :
    ∃ e, ∀ k, v k < x e k := by
  let U := fun e => {k | v k < x e k}
  have cover : Set.univ ⊆ ⋃ e, U e := by
    intro k _
    obtain ⟨e,he⟩ := h k
    exact Set.mem_iUnion.mpr ⟨e,he⟩
  have ds : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨l,hi,hj⟩ := dir i j
    exact ⟨l,fun k hk => lt_of_lt_of_le hk (hi k),fun k hk => lt_of_lt_of_le hk (hj k)⟩
  obtain ⟨e,he⟩ := isCompact_univ.elim_directed_cover U
    (fun i => isOpen_lt cv (cx i)) cover ds
  exact ⟨e,fun k => he (Set.mem_univ k)⟩

/-- A directed source limit and the infimum of spectral ratios can be
exchanged. The finite target readings can vanish. -/
theorem limit_comparison (x : E → K → ℝ≥0∞) (y : D → K → ℝ≥0∞)
    (cx : ∀ e, Continuous (x e)) (cy : ∀ d, Continuous (y d))
    (dir : Directed (· ≤ ·) x)
    (pos : ∀ k, ∃ e, 0 < x e k) (fin : ∀ d k, y d k ≠ ⊤)
    (r : E → D → ℝ≥0∞)
    (hr : ∀ e d a, a ≤ r e d ↔ ∀ k, a * y d k ≤ x e k)
    (a : ℝ≥0∞) :
    (a ≤ ⨅ d, ⨆ e, r e d) ↔ ∀ k, a * (⨆ d, y d k) ≤ ⨆ e, x e k := by
  constructor
  · intro h k
    rw [ENNReal.mul_iSup]
    refine iSup_le fun d => ?_
    have b := h.trans (iInf_le (fun j => ⨆ e, r e j) d)
    refine (mul_le_mul_left b (y d k)).trans ?_
    rw [ENNReal.iSup_mul]
    exact iSup_le fun e =>
      ((hr e d _).mp le_rfl k).trans (le_iSup (fun i => x i k) e)
  intro h
  rw [le_iInf_iff]
  intro d
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  have tf : t ≠ ⊤ := (ht.trans_le le_top).ne
  have cv := (ENNReal.continuous_const_mul tf).comp (cy d)
  have hl : ∀ k, ∃ e, t * y d k < x e k := by
    intro k
    by_cases z : y d k = 0
    · rw [z,mul_zero]
      exact pos k
    apply lt_iSup_iff.mp
    exact (ENNReal.mul_lt_mul_left z (fin d k) ht).trans_le
      ((mul_le_mul_right (le_iSup (fun i => y i k) d) a).trans (h k))
  obtain ⟨e,he⟩ := common_index x (fun k => t * y d k) cx cv dir hl
  exact ((hr e d t).mpr (fun k => (he k).le)).trans (le_iSup (fun i => r i d) e)

/-- The extended ratio omits infinite numerators and zero denominators. -/
theorem limit_formula (x : E → K → ℝ≥0∞) (y : D → K → ℝ≥0∞)
    (cx : ∀ e, Continuous (x e)) (cy : ∀ d, Continuous (y d))
    (dir : Directed (· ≤ ·) x)
    (pos : ∀ k, ∃ e, 0 < x e k) (fin : ∀ d k, y d k ≠ ⊤)
    (r : E → D → ℝ≥0∞)
    (hr : ∀ e d, r e d =
      sInf {z | ∃ k, x e k ≠ ⊤ ∧ 0 < y d k ∧ z = x e k / y d k}) :
    (⨅ d, ⨆ e, r e d) = sInf {z | ∃ k, (⨆ e, x e k) ≠ ⊤ ∧
      0 < (⨆ d, y d k) ∧ z = (⨆ e, x e k) / (⨆ d, y d k)} := by
  apply le_antisymm_iff.mpr
  have h : ∀ a, (a ≤ ⨅ d, ⨆ e, r e d) ↔
      a ≤ sInf {z | ∃ k, (⨆ e, x e k) ≠ ⊤ ∧ 0 < (⨆ d, y d k) ∧
        z = (⨆ e, x e k) / (⨆ d, y d k)} := by
    intro a
    rw [spectral_ratio_le_iff (fun k => ⨆ e, x e k) (fun k => ⨆ d, y d k)]
    apply limit_comparison x y cx cy dir pos fin r
    intro e d b
    rw [hr e d,spectral_ratio_le_iff]
  exact ⟨(h _).mp le_rfl,(h _).mpr le_rfl⟩

end StateMixtures
