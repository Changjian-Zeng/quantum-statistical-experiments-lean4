import Mathlib

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fractions (G : AddSubgroup E) : AddSubgroup E where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • x ∈ G}
  zero_mem' := ⟨1, by decide, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn, h⟩
    exact ⟨n, hn, by rw [smul_neg]; exact G.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨m*n, by positivity, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_smul, mul_comm, mul_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul ℝ n ((m : ℝ) • y)]
    exact G.add_mem (G.nsmul_mem hx m) (G.nsmul_mem hy n)

theorem real_closed (G : AddSubgroup E) {x : E}
    (hx : x ∈ (fractions G).topologicalClosure) (a : ℝ) :
    a • x ∈ (fractions G).topologicalClosure := by
  have hc := (fractions G).isClosed_topologicalClosure
  refine Rat.denseRange_cast.induction_on (p := fun b : ℝ =>
    b • x ∈ (fractions G).topologicalClosure) a
    (hc.preimage (continuous_id.smul continuous_const)) ?_
  intro q
  refine closure_minimal (s := (fractions G : Set E))
    (t := {z | (q : ℝ) • z ∈ (fractions G).topologicalClosure}) ?_
    (hc.preimage (continuous_const.smul continuous_id)) hx
  rintro z ⟨n, hn, hz⟩
  apply subset_closure (s := (fractions G : Set E))
  refine ⟨q.den*n, Nat.mul_pos q.den_pos hn, ?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Nat.cast_mul, smul_smul, Rat.cast_def, show (q.den : ℝ) * n *
    (q.num / (q.den : ℝ)) = q.num * (n : ℝ) by field_simp,
    mul_smul, Int.cast_smul_eq_zsmul]
  exact G.zsmul_mem hz _

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem separate (G : AddSubgroup C(K, ℝ)) (bad : ∀ f ∈ G, ¬∀ k, 0 < f k) :
    ∃ L : C(K, ℝ) →ₗ[ℝ] ℝ, (∀ f, 0 ≤ f → 0 ≤ L f) ∧ L 1 = 1 ∧ ∀ f ∈ G, L f = 0 := by
  let S : Set C(K, ℝ) := {f | ∀ k, 0 < f k}
  have ho : IsOpen S := by
    simpa [MapsTo, S, Set.ofPred_forall] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := K)) (isOpen_Ioi (a := (0 : ℝ))))
  have cv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab k
    change 0 < a * f k + b * g k
    have := hf k
    have := hg k
    rcases ha.eq_or_lt with e|e
    · rw [← e, show b = 1 by linarith]; simpa
    exact add_pos_of_pos_of_nonneg (mul_pos e (hf k)) (mul_nonneg hb (hg k).le)
  let H := (fractions G).topologicalClosure
  have ch : Convex ℝ (H : Set C(K, ℝ)) := fun _ hf _ hg a b _ _ _ =>
    H.add_mem (real_closed G hf a) (real_closed G hg b)
  have dis : Disjoint S (H : Set C(K, ℝ)) := by
    have d : S ∩ (fractions G : Set C(K, ℝ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro f ⟨hf,n,hn,h⟩
      exact bad _ h fun k => mul_pos (by exact_mod_cast hn : (0:ℝ) < n) (hf k)
    rw [Set.disjoint_iff_inter_eq_empty]
    change S ∩ closure (fractions G : Set C(K, ℝ)) = ∅
    exact Set.eq_empty_of_subset_empty (by simpa [d] using
      (ho.inter_closure (t := (fractions G : Set C(K, ℝ)))))
  obtain ⟨l,u,hl,hu⟩ := geometric_hahn_banach_open cv ho ch dis
  have un : u ≤ 0 := by simpa using hu 0 H.zero_mem
  have p : l 1 < 0 := (hl 1 (fun _ => one_pos)).trans_le un
  have van : ∀ f ∈ H, 0 ≤ l f := by
    intro f hf
    by_contra! h
    have e := hu _ (real_closed G hf ((u-1) / l f))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at e
    linarith
  refine ⟨(l 1)⁻¹ • l.toLinearMap, ?_, ?_, ?_⟩
  · intro f hf
    change 0 ≤ (l 1)⁻¹ * l f
    apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr p.le)
    by_contra! h
    have e := hl (1 + (-l 1 / l f) • f) (fun k =>
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg (neg_nonneg.mpr p.le) h.le) (hf k)))
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at e
    linarith
  · exact inv_mul_cancel₀ p.ne
  · intro f hf
    have h : f ∈ H := subset_closure (s := (fractions G : Set C(K, ℝ)))
      (show f ∈ fractions G from ⟨1, by decide, by simpa⟩)
    have e := van _ (H.neg_mem h)
    rw [map_neg] at e
    change (l 1)⁻¹ * l f = 0
    rw [le_antisymm (by linarith : l f ≤ 0) (van f h), mul_zero]

end DivergenceBarycenter
