import Mathlib

noncomputable section
namespace NestCompact
open Filter Set
open scoped ENNReal Topology

abbrev D := Set.Ioo (0:ℝ) 1

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f g : D → K → ℝ≥0∞} {R : D → D → ℝ≥0∞} {r t : ℝ}

theorem left_limit {A : ℝ → ℝ≥0∞} {b : ℝ≥0∞} (h : Continuous A) (hr : 0 < r)
    (p : ∀ t, 0 < t → t < r → A t ≤ b) : A r ≤ b := by
  have : (𝓝[<] r).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine le_of_tendsto ((h.tendsto r).mono_left (nhdsWithin_le_nhds (s:=Iio r))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr),
    self_mem_nhdsWithin] with t ht htr
  exact p t ht htr

theorem compact_choice (cf : ∀ e, Continuous (f e)) (anti : Antitone f)
    {a : K → ℝ≥0∞} (ca : Continuous a) (h : ∀ k, a k < ⨆ e, f e k) :
    ∃ e, ∀ k, a k < f e k := by
  let U : D → Set K := fun e => {k | a k < f e k}
  have co (e : D) : IsOpen (U e) := isOpen_lt ca (cf e)
  have cover : (univ : Set K) ⊆ ⋃ e, U e := by
    intro k _
    exact mem_iUnion.mpr (lt_iSup_iff.mp (h k))
  have mono {e d : D} (he : d ≤ e) : U e ⊆ U d :=
    fun k hk => lt_of_lt_of_le hk (anti he k)
  have dir : Directed (· ⊆ ·) U :=
    fun e d => ⟨min e d,mono (min_le_left _ _),mono (min_le_right _ _)⟩
  have : Nonempty D := ⟨⟨1/2,by norm_num⟩⟩
  obtain ⟨e,he⟩ := isCompact_univ.elim_directed_cover U co cover dir
  exact ⟨e,fun k => he (mem_univ k)⟩

theorem common (cf : ∀ e, Continuous (f e)) (cg : ∀ d, Continuous (g d))
    (gfin : ∀ d k, g d k ≠ ⊤) (anti : Antitone f) (pos : ∃ e, ∀ k, 0 < f e k)
    (hr : 0 < r)
    (h : ∀ k, ENNReal.ofReal r * (⨆ d, g d k) ≤ ⨆ e, f e k)
    (d : D) (_ht : 0 < t) (htr : t < r) :
    ∃ e, ∀ k, ENNReal.ofReal t * g d k < f e k := by
  refine compact_choice cf anti
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (cg d)) ?_
  intro k
  by_cases hz : g d k = 0
  · obtain ⟨e,p⟩ := pos
    rw [hz,mul_zero]
    exact (p k).trans_le (le_iSup (fun e => f e k) e)
  have a := ENNReal.mul_lt_mul_left hz (gfin d k)
    ((ENNReal.ofReal_lt_ofReal_iff hr).mpr htr)
  refine a.trans_le (le_trans ?_ (h k))
  exact mul_le_mul_right (le_iSup (fun u => g u k) d) _

omit [TopologicalSpace K] [CompactSpace K] in
theorem necessary (gfin : ∀ d k, g d k ≠ ⊤)
    (test : ∀ e d (t : ℝ), 0 < t → (ENNReal.ofReal t ≤ R e d ↔
      ∀ k, ENNReal.ofReal t * g d k ≤ f e k))
    (hr : 0 < r) (h : ENNReal.ofReal r ≤ ⨅ d, ⨆ e, R e d) :
    ∀ k, ENNReal.ofReal r * (⨆ d, g d k) ≤ ⨆ e, f e k := by
  intro k
  rw [ENNReal.mul_iSup]
  refine iSup_le fun d => ?_
  apply left_limit ((ENNReal.continuous_mul_const (gfin d k)).comp ENNReal.continuous_ofReal) hr
  intro t ht lt
  have l : ENNReal.ofReal t < ⨆ e, R e d :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).mpr lt).trans_le (h.trans (iInf_le _ d))
  obtain ⟨e,m⟩ := lt_iSup_iff.mp l
  exact ((test e d t ht).mp m.le k).trans (le_iSup (fun e => f e k) e)

theorem single_iff (cf : ∀ e, Continuous (f e)) (cg : ∀ d, Continuous (g d))
    (gfin : ∀ d k, g d k ≠ ⊤) (anti : Antitone f) (pos : ∃ e, ∀ k, 0 < f e k)
    (test : ∀ e d (t : ℝ), 0 < t → (ENNReal.ofReal t ≤ R e d ↔
      ∀ k, ENNReal.ofReal t * g d k ≤ f e k))
    (hr : 0 < r) :
    ENNReal.ofReal r ≤ ⨅ d, ⨆ e, R e d ↔
      ∀ k, ENNReal.ofReal r * (⨆ d, g d k) ≤ ⨆ e, f e k := by
  refine ⟨necessary gfin test hr,fun h => le_iInf fun d => ?_⟩
  apply left_limit ENNReal.continuous_ofReal hr
  intro t ht htr
  obtain ⟨e,p⟩ := common cf cg gfin anti pos hr h d ht htr
  exact ((test e d t ht).mpr (fun k => (p k).le)).trans (le_iSup (fun e => R e d) e)

end NestCompact
#print axioms NestCompact.D
#print axioms NestCompact.left_limit
#print axioms NestCompact.compact_choice
#print axioms NestCompact.common
#print axioms NestCompact.necessary
#print axioms NestCompact.single_iff
