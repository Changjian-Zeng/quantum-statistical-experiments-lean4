import QuantumCommon.AdaptiveSort
import QuantumCommon.AdaptiveAllocation

/-! Transport a single allocation from an ordered path to all strict cuts. -/
namespace QuantumCommon

variable {I : Type} [Fintype I]

private theorem path_total {A : Type} [AddCommMonoid A] (e : Fin (Fintype.card I) ≃ I)
    (f : I → A) (g : ℕ → A) (he : ∀ i, f (e i) = g i.val) :
    ∑ i, f i = ∑ j ∈ Finset.range (Fintype.card I), g j := by
  rw [← e.sum_comp f]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun i _ => Finset.mem_range.mpr i.isLt
  · exact fun _ _ _ _ h => Fin.ext h
  · exact fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  · exact fun i _ => he i

private theorem path_head {A : Type} [AddCommMonoid A] (e : Fin (Fintype.card I) ≃ I)
    (f : I → A) (g : ℕ → A) (he : ∀ i, f (e i) = g i.val)
    (H : I → Prop) [DecidablePred H] {k : ℕ} (hk : k ≤ Fintype.card I)
    (h : ∀ i, H (e i) ↔ i.val < k) :
    (∑ i, if H i then f i else 0) = ∑ j ∈ Finset.range k, g j := by
  rw [← e.sum_comp (fun i => if H i then f i else 0)]
  simp only [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun i hi => Finset.mem_range.mpr ((h i).mp (Finset.mem_filter.mp hi).2)
  · exact fun _ _ _ _ h' => Fin.ext h'
  · intro j hj
    let l : Fin (Fintype.card I) := ⟨j, (Finset.mem_range.mp hj).trans_le hk⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h l).mpr (Finset.mem_range.mp hj)⟩, rfl⟩
  · exact fun i _ => he i

private theorem path_tail {A : Type} [AddCommGroup A] (f : I → A)
    (H : I → Prop) [DecidablePred H] :
    (∑ i, if H i then 0 else f i) = (∑ i, f i) - ∑ i, if H i then f i else 0 := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem adaptive_ordered_path (a b : I → ℝ) (c : I → ℂ) (p q : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (_hp : 0 < p) (hq : 0 < q) :
    ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ 2 * ‖c i‖) ∧
      (∑ i, r i) = ‖∑ i, c i‖ ∧
      ∀ u : ℝ, 0 ≤ u →
        (p < u*q → ‖∑ i, c i‖ * (∑ i, if u*b i < a i then r i else 0) ≤
          2 * ‖∑ i, if u*b i < a i then c i else 0‖^2) ∧
        (u*q < p → ‖∑ i, c i‖ * (∑ i, if u*b i < a i then 0 else r i) ≤
          2 * ‖∑ i, if u*b i < a i then 0 else c i‖^2) := by
  obtain ⟨e,k,hk,hsize,hcut⟩ := adaptive_sort a b ha hb
  let n := Fintype.card I
  let f (j : ℕ) := if hj : j < n then c (e ⟨j,hj⟩) else 0
  have hf (i : Fin n) : c (e i) = f i.val := by simp [f, i.isLt]
  let C (i : ℕ) := ∑ j ∈ Finset.range i, f j
  have htotal : (∑ i, c i) = C n := path_total e c f hf
  obtain ⟨R,hn,hd,hs,hL,hR⟩ := adaptive_allocation C (hsize (p/q)) (by simp [C])
  let r (i : I) := R (e.symm i).val
  have hr (i : Fin n) : r (e i) = R i.val := by simp [r]
  have hra : (∑ i, r i) = ∑ j ∈ Finset.range n, R j := path_total e r R hr
  refine ⟨r, fun i => hn _ (e.symm i).isLt, ?_, hra.trans (hs.trans (congrArg norm htotal.symm)), ?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hr, hf]
    refine (hd _ j.isLt).trans_eq ?_
    simp [C, Finset.sum_range_succ]
  · intro u hu
    have h₁ := path_head e c f hf (fun i => u*b i < a i) (hsize u) (hcut u hu)
    have h₂ := path_head e r R hr (fun i => u*b i < a i) (hsize u) (hcut u hu)
    constructor
    · intro h
      rw [htotal, h₂, h₁]
      exact hL _ (hk ((div_lt_iff₀ hq).mpr h).le)
    · intro h
      rw [path_tail r (fun i => u*b i < a i), path_tail c (fun i => u*b i < a i),
        htotal, hra, h₂, h₁]
      have he : (∑ j ∈ Finset.range n, R j) - ∑ j ∈ Finset.range (k u), R j =
          ∑ j ∈ Finset.Ico (k u) n, R j := by
        rw [sub_eq_iff_eq_add, add_comm]
        exact (Finset.sum_range_add_sum_Ico R (hsize u)).symm
      rw [he]
      exact hR _ (hk ((lt_div_iff₀ hq).mpr h).le) (hsize u)

end QuantumCommon
