import PhysicalRisk
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

section Objective
variable {I U V W : Type}

def optimum (f : (I → ℝ) → ℝ) (X : U → I → ℝ) := ⨅ t, f (X t)

def aggregation (f : (I → ℝ) → ℝ) : Prop :=
  Monotone f ∧ f 0 = 0 ∧ ∀ a b, f (a+b) ≤ f a + f b

theorem opt_le {f : (I → ℝ) → ℝ} (hf : aggregation f)
    {X : U → I → ℝ} (h : ∀ u i, 0 ≤ X u i) (u) : optimum f X ≤ f (X u) := by
  refine ciInf_le ⟨0, ?_⟩ u
  rintro _ ⟨v,rfl⟩
  exact hf.2.1.ge.trans (hf.1 (show 0 ≤ X v from h v))

theorem bounds [Nonempty U] [Nonempty V] [Nonempty W]
    {f : (I → ℝ) → ℝ} (hf : aggregation f)
    {X : U → I → ℝ} {Y : V → I → ℝ} {Z : W → I → ℝ}
    (hx : ∀ u i, 0 ≤ X u i) (hz : ∀ w i, 0 ≤ Z w i)
    (up : ∀ u, ∃ w, Z w ≤ X u) (lo : ∀ w v, ∃ u, X u ≤ Y v + Z w) :
    optimum f X - optimum f Y ≤ optimum f Z ∧ optimum f Z ≤ optimum f X := by
  constructor
  · apply le_ciInf
    intro w
    rw [sub_le_comm]
    apply le_ciInf
    intro v
    obtain ⟨u,hu⟩ := lo w v
    exact sub_le_iff_le_add.mpr ((opt_le hf hx u).trans ((hf.1 hu).trans (hf.2.2 _ _)))
  · apply le_ciInf
    intro u
    obtain ⟨w,hw⟩ := up u
    exact (opt_le hf hz w).trans (hf.1 hw)

def weighted [Fintype I] (w x : I → ℝ) := ∑ i, w i * x i

theorem weighted_agg [Fintype I] {w : I → ℝ} (h : ∀ i, 0 ≤ w i) :
    aggregation (weighted w) := by
  refine ⟨fun _ _ e => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (h i),
    by simp [weighted],fun a b => ?_⟩
  simp [weighted, mul_add, Finset.sum_add_distrib]

def worst (x : I → ℝ) := ⨆ i, x i

theorem worst_agg [Finite I] [Nonempty I] : aggregation (worst (I := I)) := by
  refine ⟨fun x y e => ciSup_le fun i => (e i).trans (le_ciSup (Finite.bddAbove_range y) i),
    by simp [worst],fun a b => ciSup_le fun i => ?_⟩
  exact add_le_add (le_ciSup (Finite.bddAbove_range a) i) (le_ciSup (Finite.bddAbove_range b) i)

end Objective

variable {X : I → Mat H} {Y : I → Mat K}
  (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))

omit [Fintype H] in
theorem test_exists [Nonempty I] : Nonempty (Test I H) := by
  let i := Classical.arbitrary I
  refine ⟨⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp⟩⟩
  split <;> [exact PosSemidef.one; exact PosSemidef.zero]

def sim (k : ℕ) (P : Restricted H K k) := loss hx hy P.val

theorem simulation_bounds [Nonempty I] {k : ℕ} (hk : 1 ≤ k)
    {f : (I → ℝ) → ℝ} (hf : aggregation f) :
    optimum f (error X) - optimum f (error Y) ≤ optimum f (sim hx hy k) ∧
    optimum f (sim hx hy k) ≤ optimum f (error X) := by
  have tx : Nonempty (Test I H) := test_exists
  have ty : Nonempty (Test I K) := test_exists
  obtain ⟨up,lo⟩ := simultaneous hx hy hk
  have t : Nonempty (Restricted H K k) := ⟨(up tx.some).choose⟩
  exact bounds hf (error_nonneg hx) (fun P => loss_nonneg hx hy P.val) up lo

theorem weighted_bounds [Nonempty I] {k : ℕ} (hk : 1 ≤ k)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    optimum (weighted w) (error X) - optimum (weighted w) (error Y) ≤
      optimum (weighted w) (sim hx hy k) ∧
    optimum (weighted w) (sim hx hy k) ≤ optimum (weighted w) (error X) :=
  simulation_bounds hx hy hk (weighted_agg hw)

theorem worst_bounds [Nonempty I] {k : ℕ} (hk : 1 ≤ k) :
    optimum worst (error X) - optimum worst (error Y) ≤ optimum worst (sim hx hy k) ∧
    optimum worst (sim hx hy k) ≤ optimum worst (error X) :=
  simulation_bounds hx hy hk worst_agg

end MultipleDecisions
