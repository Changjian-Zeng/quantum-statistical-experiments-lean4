import AnchorCost
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace ArcOrder
open Matrix QCert Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem cone_separate {O : Type} [Fintype O] [DecidableEq O]
    {S : Set (Fin 2 → Sq O)} (c : IsCompact S) (v : Convex ℝ S) :
    (¬ ∃ W ∈ S, W ≤ 0) ↔ ∃ f : (Fin 2 → Sq O) →L[ℝ] ℝ,
      (∀ X, 0 ≤ X → 0 ≤ f X) ∧ ∀ W ∈ S, 0 < f W := by
  constructor
  · intro h
    have dis : Disjoint (Iic (0 : Fin 2 → Sq O)) S :=
      Set.disjoint_left.mpr fun W hn hw => h ⟨W, hw, hn⟩
    obtain ⟨f, u, t, below, lt, above⟩ :=
      geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic v c dis
    have pu : 0 < u := by simpa only [map_zero] using below 0 self_mem_Iic
    refine ⟨f, ?_, fun W hw => (pu.trans lt).trans (above W hw)⟩
    intro X hx
    by_contra! e
    have p : 0 < -f X := neg_pos.mpr e
    have l : (u / -f X) • (-X) ≤ 0 :=
      smul_nonpos_of_nonneg_of_nonpos (div_pos pu p).le (neg_nonpos.mpr hx)
    have z := below _ l
    rw [map_smul, map_neg, smul_eq_mul, div_mul_cancel₀ _ p.ne'] at z
    exact lt_irrefl u z
  · rintro ⟨f, hf, pos⟩ ⟨W, hw, h⟩
    have z := hf (-W) (neg_nonneg.mpr h)
    rw [map_neg] at z
    exact (pos W hw).not_ge (neg_nonneg.mp z)

end ArcOrder
#print axioms ArcOrder.cone_separate
