import QuantumSpectral.Multiplicative

/-! Common approximate priors on a compact index space. -/
namespace QuantumSpectral
open Set

theorem finite_prior_approx {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (V : Set (K → ℝ)) (hc : ∀ f ∈ V, Continuous f)
    (hn : ∀ f ∈ V, ∀ x, 0 ≤ f x)
    (hm : ∀ f ∈ V, ∀ g ∈ V, (fun x => f x * g x) ∈ V)
    (hit : ∀ f ∈ V, ∃ x, 1 ≤ f x) (unit : (fun _ => (1:ℝ)) ∈ V)
    (F : Finset (K → ℝ)) (hf : ∀ f ∈ F, f ∈ V) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∃ p : Fin n → K, ∃ w : Fin n → ℝ, Prior w ∧
      ∀ f ∈ F, 1-ε ≤ ∑ i, w i * f (p i) := by
  classical
  let W (x : K) := ⋂ f : ↥F, {y : K | f.val y < f.val x + ε}
  have op (x : K) : IsOpen (W x) :=
    isOpen_iInter_of_finite fun f => isOpen_lt (hc _ (hf _ f.property)) continuous_const
  have center (x : K) : x ∈ W x :=
    mem_iInter.mpr fun _ => lt_add_of_pos_right _ he
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W op
    (fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let p (i : Fin n) := (e i).val
  have cover (x : K) : ∃ i, x ∈ W (p i) := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨i, by simpa [p, hi] using hxy⟩
  let U : Set (Fin n → ℝ) :=
    {v | ∃ g ∈ V, ∀ i, ∀ y ∈ W (p i), g y ≤ v i}
  have one : U.Nonempty := ⟨fun _ => 1, _, unit, fun _ _ _ => le_rfl⟩
  have pos : ∀ v ∈ U, ∀ i, 0 ≤ v i := by
    rintro v ⟨g, hg, bound⟩ i
    exact (hn g hg _).trans (bound i _ (center _))
  have prod : ∀ v ∈ U, ∀ w ∈ U, (fun i => v i * w i) ∈ U := by
    rintro v hv w ⟨g, hg, bg⟩
    have vp := pos v hv
    obtain ⟨f, hf, bf⟩ := hv
    refine ⟨_, hm f hf g hg, fun i y hy => ?_⟩
    exact mul_le_mul (bf i y hy) (bg i y hy) (hn g hg y) (vp i)
  have low : ∀ v ∈ U, 1 ≤ ∑ i, v i := by
    intro v hv
    have vp := pos v hv
    obtain ⟨g, hg, bg⟩ := hv
    obtain ⟨x, hx⟩ := hit g hg
    obtain ⟨i, hi⟩ := cover x
    exact (hx.trans (bg i x hi)).trans
      (Finset.single_le_sum (f := v) (fun j _ => vp j) (Finset.mem_univ i))
  obtain ⟨w, hw, lower⟩ := multiplicative_prior U one pos prod low
  refine ⟨n, p, w, hw, fun f hF => ?_⟩
  have v : (fun i => f (p i) + ε) ∈ U := by
    refine ⟨f, hf f hF, fun i y hy => ?_⟩
    exact le_of_lt (mem_iInter.mp hy (⟨f,hF⟩ : ↥F))
  have h := lower _ v
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul] at h
  exact sub_le_iff_le_add.mpr h

end QuantumSpectral
