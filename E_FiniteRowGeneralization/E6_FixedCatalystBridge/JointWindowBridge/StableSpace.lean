import TraceCenter

noncomputable section
namespace LieMemory
open Matrix Module
variable {d : ℕ} {G W : Submodule ℝ (Space d)} {H : Space d}

def Stable (H : Space d) (W : Submodule ℝ (Space d)) := ∀ w ∈ W, action H w ∈ W

def stableHull (H : Space d) (S : Set (Space d)) : Submodule ℝ (Space d) where
  carrier := {X | ∀ V : Submodule ℝ (Space d), ClosedUnderAction V → Stable H V → S ⊆ V → X ∈ V}
  add_mem' hx hy V hV hS i := V.add_mem (hx V hV hS i) (hy V hV hS i)
  zero_mem' V _ _ _ := V.zero_mem
  smul_mem' r _ hx V hV hS i := V.smul_mem r (hx V hV hS i)

theorem stable_includes (H : Space d) (S : Set (Space d)) : S ⊆ stableHull H S :=
  fun _ hx _ _ _ i => i hx

theorem stable_closed (H : Space d) (S : Set (Space d)) : ClosedUnderAction (stableHull H S) :=
  fun X hx Y hy V hv hs i => hv X (hx V hv hs i) Y (hy V hv hs i)

theorem stable_action (H : Space d) (S : Set (Space d)) : Stable H (stableHull H S) :=
  fun X hx V hv hs i => hs X (hx V hv hs i)

theorem stable_subset (H : Space d) (S : Set (Space d)) :
    stableHull H S ≤ hull (insert H S) := by
  intro X hx
  have hc := hull_closed (insert H S)
  have hH : H ∈ hull (insert H S) := hull_includes _ (Set.mem_insert _ _)
  exact hx _ hc (hc H hH) (fun _ hs => hull_includes _ (Set.mem_insert_of_mem _ hs))

theorem affine_action (r s : ℝ) (H x y : Space d) :
    action (r • H + x) (s • H + y) =
      r • action H y - s • action H x + action x y := by
  have e : (r • H + x)*(s • H + y)-(s • H + y)*(r • H + x) =
      r • (H*y-y*H) - s • (H*x-x*H) + (x*y-y*x) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,smul_sub,smul_comm r s]
    abel
  change Complex.I • ((r • H + x)*(s • H + y)-(s • H + y)*(r • H + x)) = _
  rw [e,smul_add,smul_sub,smul_comm Complex.I r,smul_comm Complex.I s]
  rfl

def augment (H : Space d) (W : Submodule ℝ (Space d)) : Submodule ℝ (Space d) :=
  Submodule.span ℝ ({H} : Set (Space d)) ⊔ W

theorem augment_iff {x : Space d} :
    x ∈ augment H W ↔ ∃ r : ℝ, ∃ w ∈ W, x = r • H + w := by
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r,z,hz,rfl⟩
  · rintro ⟨r,w,hw,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨r,rfl⟩,w,hw,rfl⟩

theorem augment_closed (cl : ClosedUnderAction W) (st : Stable H W) :
    ClosedUnderAction (augment H W) := by
  intro x hx y hy
  obtain ⟨r,u,hu,rfl⟩ := augment_iff.mp hx
  obtain ⟨s,v,hv,rfl⟩ := augment_iff.mp hy
  rw [affine_action]
  exact (show W ≤ augment H W from le_sup_right)
    (W.add_mem (W.sub_mem (W.smul_mem _ (st v hv)) (W.smul_mem _ (st u hu))) (cl u hu v hv))

theorem generated_eq (H : Space d) (S : Set (Space d)) :
    hull (insert H S) = augment H (stableHull H S) := by
  have hH : H ∈ hull (insert H S) := hull_includes _ (Set.mem_insert _ _)
  apply le_antisymm
  · intro x hx
    apply hx _ (augment_closed (stable_closed H S) (stable_action H S))
    rintro y (rfl|hy)
    · exact augment_iff.mpr ⟨1,0,Submodule.zero_mem _,by simp⟩
    · exact augment_iff.mpr ⟨0,y,stable_includes H S hy,by simp⟩
  · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hH)) (stable_subset H S)

theorem generated_center {S : Set (Space d)} (herm : hull (insert H S) ≤ hermitianPart d) :
    ∃ C, Decomposition (hull (insert H S)) (stableHull H S) C H ∧
      ∀ w ∈ stableHull H S, (C*w).trace.re = 0 := by
  have sub := stable_subset H S
  apply construct_center sub (sub.trans herm) (stable_closed H S) (stable_action H S)
    (hull_includes _ (Set.mem_insert _ _))
  intro X hx
  rw [generated_eq] at hx
  exact augment_iff.mp hx

def directions {h : ℕ} (X : Fin h → Space d) (a : Fin h) :=
  stableHull (anchor (X a)) (Set.range (fun j => direction (X a) (X j)))

theorem logarithmic_peak {h : ℕ} (X : Fin h → Space d) (a : Fin h) :
    (∃ w ∈ directions X a, degree (directions X a) (anchor (X a) + w) = 2 * exponent X a) ∧
    (∀ w ∈ directions X a, degree (directions X a) (anchor (X a) + w) ≤ 2 * exponent X a) := by
  obtain ⟨C,hc,_⟩ := generated_center (H := anchor (X a))
    (S := Set.range (fun j => direction (X a) (X j))) (generated_hermitian X a)
  rw [← exact_exponent X a]
  exact affine_peak hc

end LieMemory
