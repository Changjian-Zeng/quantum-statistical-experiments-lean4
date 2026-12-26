import ConeSeparate

noncomputable section
namespace ArcOrder
open Matrix QCert Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

theorem joint_separate {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {S : Set (Sq I × (Fin 2 → Sq O))} (c : IsCompact S) (v : Convex ℝ S) :
    (¬ ∃ W ∈ S, W.1 = 0 ∧ W.2 ≤ 0) ↔ ∃ (g : Sq I →L[ℝ] ℝ) (f : (Fin 2 → Sq O) →L[ℝ] ℝ),
      (∀ X, 0 ≤ X → 0 ≤ f X) ∧ ∀ W ∈ S, 0 < g W.1 + f W.2 := by
  constructor
  · intro h
    let T := ({0} : Set (Sq I)) ×ˢ Iic (0 : Fin 2 → Sq O)
    have cv : Convex ℝ T := (convex_singleton 0).prod (convex_Iic _)
    have cl : IsClosed T := isClosed_singleton.prod isClosed_Iic
    have dis : Disjoint T S :=
      disjoint_left.mpr fun W ht hw => h ⟨W, hw, ht.1, ht.2⟩
    obtain ⟨F, u, t, below, lt, above⟩ := geometric_hahn_banach_closed_compact cv cl v c dis
    let g := F.comp (ContinuousLinearMap.inl ℝ (Sq I) (Fin 2 → Sq O))
    let f := F.comp (ContinuousLinearMap.inr ℝ (Sq I) (Fin 2 → Sq O))
    have pu : 0 < u := by
      have z : (0 : Sq I × (Fin 2 → Sq O)) ∈ T := ⟨rfl, self_mem_Iic⟩
      simpa only [map_zero] using below 0 z
    refine ⟨g, f, ?_, ?_⟩
    · intro X hx
      by_contra! e
      have p : 0 < -f X := neg_pos.mpr e
      have l : (u / -f X) • (-X) ≤ 0 :=
        smul_nonpos_of_nonneg_of_nonpos (div_pos pu p).le (neg_nonpos.mpr hx)
      have z : f ((u / -f X) • (-X)) < u := below (0, _) ⟨rfl, l⟩
      rw [map_smul, map_neg, smul_eq_mul, div_mul_cancel₀ _ p.ne'] at z
      exact lt_irrefl u z
    · intro W hw
      change 0 < F (W.1, 0) + F (0, W.2)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
      exact (pu.trans lt).trans (above W hw)
  · rintro ⟨g, f, hf, pos⟩ ⟨W, hw, e, h⟩
    have z := hf (-W.2) (neg_nonneg.mpr h)
    have p := pos W hw
    rw [e, map_zero, zero_add] at p
    rw [map_neg] at z
    exact p.not_ge (neg_nonneg.mp z)

end ArcOrder
#print axioms ArcOrder.joint_separate
