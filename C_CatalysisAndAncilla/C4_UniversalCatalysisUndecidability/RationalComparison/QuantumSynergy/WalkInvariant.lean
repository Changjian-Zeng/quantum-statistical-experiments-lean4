import MultiHypCatalysis.SynergyPhaseHierarchy

/-! In the simultaneous walk graph, a color missing at every vertex of
a component cannot appear anywhere in a word read inside that component.
The invariant is local and places no bound on the word length. -/
namespace QuantumSynergy
open MultiHypCatalysis

variable {h L : ℕ}

private theorem avoids_color (x y : Fin L → Fin h) (miss : Fin L → Fin L → Fin h)
    (avn : ∀ p q, x p = y q → x p ≠ miss p q)
    (step : ∀ p q u v, x p = y q → x u = y v →
      p.val ≤ u.val + 1 → u.val ≤ p.val + 1 →
      q.val ≤ v.val + 1 → v.val ≤ q.val + 1 → miss p q = miss u v)
    (p q : Fin L) (ps qs : List (Fin L))
    (same : (p :: ps).map x = (q :: qs).map y)
    (left : IsLazyAdj (p :: ps)) (right : IsLazyAdj (q :: qs)) :
    miss p q ∉ (p :: ps).map x := by
  induction ps generalizing p q qs with
  | nil =>
    have head : x p = y q := (List.cons.inj same).1
    simp [(avn p q head).symm]
  | cons u us ih =>
    obtain ⟨head, tail⟩ := List.cons.inj same
    cases qs with
    | nil => simp at tail
    | cons v vs =>
      have next : x u = y v := (List.cons.inj tail).1
      have keep := step p q u v head next left.1.1 left.1.2 right.1.1 right.1.2
      rw [List.map_cons, List.mem_cons, not_or]
      refine ⟨(avn p q head).symm, ?_⟩
      rw [keep]
      exact ih u v vs tail left.2 right.2

/-- Any local certificate excludes a common nonzero spanning word,
including walks with arbitrary reversals or stationary steps. -/
theorem walk_exclusion (x y : Fin L → Fin h) (miss : Fin L → Fin L → Fin h)
    (avn : ∀ p q, x p = y q → x p ≠ miss p q)
    (step : ∀ p q u v, x p = y q → x u = y v →
      p.val ≤ u.val + 1 → u.val ≤ p.val + 1 →
      q.val ≤ v.val + 1 → v.val ≤ q.val + 1 → miss p q = miss u v)
    (sx : ∀ i, ∃ j, x j = i) (sy : ∀ i, ∃ j, y j = i)
    (w : List (Fin h)) (hw : IsSpanningWord w) (ne : w ≠ [])
    (hx : matWordProd (pathColorExp x) w ≠ 0)
    (hy : matWordProd (pathColorExp y) w ≠ 0) : False := by
  obtain ⟨ps, ex, ax⟩ := (matWordProd_pathColorExp_ne_zero_iff x sx ne).mp hx
  obtain ⟨qs, ey, ay⟩ := (matWordProd_pathColorExp_ne_zero_iff y sy ne).mp hy
  cases ps with
  | nil => exact ne ex.symm
  | cons p ps =>
    cases qs with
    | nil => exact ne ey.symm
    | cons q qs =>
      apply avoids_color x y miss avn step p q ps qs (ex.trans ey.symm) ax ay
      rw [ex]
      exact hw _

private theorem ordered_walk (ps : List (Fin L)) (start : ℕ)
    (atIndex : ∀ i (hi : i < ps.length), ps[i].val = start + i) :
    IsLazyAdj ps := by
  induction ps generalizing start with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => trivial
    | cons q qs =>
      have hp : p.val = start + 0 := atIndex 0 (by simp)
      have hq : q.val = start + 1 := atIndex 1 (by simp)
      refine ⟨⟨by omega, by omega⟩, ih (start + 1) ?_⟩
      intro i hi
      rw [show start + 1 + i = start + (i + 1) by omega]
      exact atIndex (i + 1) (by simpa using hi)

/-- Traversal from the first to the last vertex reads every color. -/
theorem path_witness (x : Fin L → Fin h) (sx : ∀ i, ∃ j, x j = i) (hp : 0 < h) :
    HasSpanningWord (pathColorExp x) := by
  have span : IsSpanningWord ((List.finRange L).map x) := by
    intro i
    obtain ⟨j, e⟩ := sx i
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, e⟩
  have ne : (List.finRange L).map x ≠ [] := by
    intro e
    have hit := span ⟨0, hp⟩
    rw [e] at hit
    exact List.not_mem_nil hit
  refine ⟨_, span, (matWordProd_pathColorExp_ne_zero_iff x sx ne).mpr
    ⟨List.finRange L, rfl, ordered_walk _ 0 ?_⟩⟩
  intro i hi
  simp [List.getElem_finRange]

end QuantumSynergy
