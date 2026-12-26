import MenuMean
import FiniteSelect

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory

theorem menu_subtype {I : Type} {g : (Unit → ℂ) → ℝ} {f : I → (Unit → ℂ) → ℝ}
    (b : Continuous g) (c : ∀ i, Continuous (f i)) (l : ∀ i w, g w ≤ f i w)
    (a : ∀ ε : ℝ, 0 < ε → ∀ w, star w ⬝ᵥ w = 1 → ∃ i, f i w < g w + ε) (q : ℝ) :
    q ≤ (∫ w, g w ∂directions Unit) ↔
      ∀ s : Finset I, ∀ _h : s.Nonempty, ∀ [_n : Nonempty ↥s],
        q ≤ ∫ w, Finset.univ.inf' (Finset.univ_nonempty (α := ↥s))
          (fun i : ↥s => f i.val w) ∂directions Unit := by
  have same (s : Finset I) (h : s.Nonempty) [Nonempty ↥s] (w : Unit → ℂ) :
      s.inf' h (fun i => f i w) =
        Finset.univ.inf' Finset.univ_nonempty (fun i : ↥s => f i.val w) := by
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun i _ => Finset.inf'_le _ i.property
    · exact Finset.le_inf' _ _ fun i hi =>
        Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : ↥s))
  rw [menu_iff b c l a q]
  constructor
  · intro m s h n
    simp_rw [← same s h]
    exact m s h
  · intro m s h
    let _ := h.to_subtype
    simp_rw [same s h]
    exact m s h

theorem menu_integrable {I : Type} {f : I → (Unit → ℂ) → ℝ} (c : ∀ i, Continuous (f i))
    (k : (Unit → ℂ) → I) (p : (Set.range k).Finite)
    (m : ∀ i, MeasurableSet {w | k w = i}) :
    Integrable (fun w => f (k w) w) (directions Unit) := by
  classical
  let F (i : I) := Set.indicator {w | k w = i} (f i)
  have integrable (i) : Integrable (F i) (directions Unit) := by
    have r : Integrable (f i) (directions Unit) := shell_int fun _ _ => (c i).continuousAt
    exact r.indicator (m i)
  have same : (fun w => f (k w) w) = (fun w => ∑ i ∈ p.toFinset, F i w) := by
    funext w
    have mem := p.mem_toFinset.mpr (Set.mem_range_self w)
    rw [Finset.sum_eq_single_of_mem _ mem]
    · exact (Set.indicator_of_mem (show w ∈ {z | k z = k w} from rfl) (f (k w))).symm
    · intro i _ ne
      exact Set.indicator_of_notMem (show w ∉ {z | k z = i} from Ne.symm ne) (f i)
  rw [same]
  exact integrable_finsetSum _ fun i _ => integrable i

theorem menu_measurable {I : Type} {g : (Unit → ℂ) → ℝ} {f : I → (Unit → ℂ) → ℝ}
    (b : Continuous g) (c : ∀ i, Continuous (f i)) (l : ∀ i w, g w ≤ f i w)
    (a : ∀ ε : ℝ, 0 < ε → ∀ w, star w ⬝ᵥ w = 1 → ∃ i, f i w < g w + ε) (q : ℝ) :
    q ≤ (∫ w, g w ∂directions Unit) ↔
      ∀ k : (Unit → ℂ) → I, (Set.range k).Finite → (∀ i, MeasurableSet {w | k w = i}) →
        Integrable (fun w => f (k w) w) (directions Unit) →
        q ≤ ∫ w, f (k w) w ∂directions Unit := by
  constructor
  · intro r k _ _ ik
    have ig : Integrable g (directions Unit) := shell_int fun _ _ => b.continuousAt
    exact r.trans (integral_mono ig ik fun w => l (k w) w)
  · intro r
    apply (menu_iff b c l a q).mpr
    intro s h
    obtain ⟨k, mk, hk⟩ := menu_selector f c s h
    have p : (Set.range k).Finite := s.finite_toSet.subset (by
      rintro _ ⟨w, rfl⟩
      exact (hk w).1)
    simp_rw [← fun w => (hk w).2]
    exact r k p mk (menu_integrable c k p mk)

theorem menu_finite {I : Type} {g : (Unit → ℂ) → ℝ} {f : I → (Unit → ℂ) → ℝ}
    (b : Continuous g) (c : ∀ i, Continuous (f i)) (l : ∀ i w, g w ≤ f i w)
    (a : ∀ ε : ℝ, 0 < ε → ∀ w, star w ⬝ᵥ w = 1 → ∃ i, f i w < g w + ε) (q : ℝ) :
    q ≤ (∫ w, g w ∂directions Unit) ↔
      ∀ k : (Unit → ℂ) → I, (Set.range k).Finite → (∀ i, MeasurableSet {w | k w = i}) →
        q ≤ ∫ w, f (k w) w ∂directions Unit := by
  rw [menu_measurable b c l a q]
  exact ⟨fun r k p m => r k p m (menu_integrable c k p m), fun r k p m _ => r k p m⟩

end SphereCalculus

#print axioms SphereCalculus.menu_subtype
#print axioms SphereCalculus.menu_integrable
#print axioms SphereCalculus.menu_measurable
#print axioms SphereCalculus.menu_finite
