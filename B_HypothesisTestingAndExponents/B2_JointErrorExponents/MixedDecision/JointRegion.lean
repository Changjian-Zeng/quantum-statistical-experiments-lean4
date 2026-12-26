import PairRegion
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I U V : Type} [Fintype I] [DecidableEq I] [Nonempty U] [Nonempty V]

def shift (R : U → I → ℝ) (S : V → I → ℝ) (d : ℝ) :=
  ∀ v, ∃ u, ∀ i, R u i ≤ S v i + d

omit [DecidableEq I] in
theorem add_constant {w : I → ℝ} (hw : prior w) (x : I → ℝ) (d : ℝ) :
    weighted w (fun i => x i + d) = weighted w x + d := by
  simp only [weighted,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul]

theorem shift_iff {R : U → I → ℝ} {S : V → I → ℝ} {d : ℝ}
    (hr : ∀ u i, 0 ≤ R u i) (hs : ∀ v i, 0 ≤ S v i)
    (hc : IsCompact (Set.range R)) (hv : Convex ℝ (Set.range R)) :
    shift R S d ↔ ∀ w, prior w → optimum (weighted w) R ≤ optimum (weighted w) S + d := by
  constructor
  · intro h w hw
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro v
    obtain ⟨u,t⟩ := h v
    rw [sub_le_iff_le_add,← add_constant hw]
    exact (opt_le (weighted_agg hw.1) hr u).trans ((weighted_agg hw.1).1 t)
  intro h v
  apply separate_upper hc hv (x := fun i => S v i + d)
  intro w hw
  rw [add_constant hw]
  exact (h w hw).trans (add_le_add_left (opt_le (weighted_agg hw.1) hs v) d)

omit [DecidableEq I] [Nonempty U] in
theorem shift_worst [Nonempty I] {R : U → I → ℝ} {S : V → I → ℝ} {d : ℝ}
    (hr : ∀ u i, 0 ≤ R u i) (h : shift R S d) :
    optimum worst R ≤ optimum worst S + d := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro v
  obtain ⟨u,t⟩ := h v
  rw [sub_le_iff_le_add]
  refine (opt_le worst_agg hr u).trans (ciSup_le fun i => ?_)
  exact (t i).trans (add_le_add_left (le_ciSup (Finite.bddAbove_range (S v)) i) _)

theorem minimax [Nonempty I] {R : U → I → ℝ} (hr : ∀ u i, 0 ≤ R u i)
    (hc : IsCompact (Set.range R)) (hv : Convex ℝ (Set.range R)) :
    optimum worst R = ⨆ p : {w : I → ℝ // prior w}, optimum (weighted p.val) R := by
  let i := Classical.arbitrary I
  have : Nonempty {w : I → ℝ // prior w} :=
    ⟨⟨Pi.single i 1, by
      constructor
      · intro j
        simp [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]⟩⟩
  have e (p : {w : I → ℝ // prior w}) : optimum (weighted p.val) R ≤ optimum worst R := by
    apply le_ciInf
    intro u
    refine (opt_le (weighted_agg p.property.1) hr u).trans ?_
    calc
      _ ≤ ∑ j, p.val j * worst (R u) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (R u)) j) (p.property.1 j)
      _ = _ := by rw [← Finset.sum_mul,p.property.2,one_mul]
  apply le_antisymm _ (ciSup_le e)
  let B := ⨆ p : {w : I → ℝ // prior w}, optimum (weighted p.val) R
  obtain ⟨u,hu⟩ := separate_upper hc hv (x := fun _ => B) (by
    intro w hw
    rw [weighted,← Finset.sum_mul,hw.2,one_mul]
    refine le_ciSup (f := fun p : {v : I → ℝ // prior v} => optimum (weighted p.val) R)
      ⟨optimum worst R,?_⟩ ⟨w,hw⟩
    rintro _ ⟨p,rfl⟩
    exact e p)
  exact (opt_le worst_agg hr u).trans (ciSup_le hu)

section Pair
variable {J H K : Type} [Fintype J] [LinearOrder J] [Nonempty J] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] {X : J → Mat H} {Y : J → Mat K}
  (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))

def additive (X : J → Mat H) (d : ℝ) :=
  ∀ w, prior w → |optimum (weighted w) (error X) - pairSum X w| ≤ d

include hx in
theorem additive_iff {d : ℝ} :
    additive X d ↔ shift (error X) (aggregate X) d ∧ shift (aggregate X) (error X) d := by
  have : Nonempty (Test J H) := test_exists
  have : Nonempty (Test Bool H) := test_exists
  rw [shift_iff (error_nonneg hx) (aggregate_nonneg hx) (compact_errors X) (convex_errors X),
    shift_iff (aggregate_nonneg hx) (error_nonneg hx) (compact_aggregate X) (convex_aggregate X)]
  constructor
  · intro h
    constructor <;> intro w hw <;> rw [sum_rule hx hw.1] <;>
      linarith [(abs_le.mp (h w hw)).1, (abs_le.mp (h w hw)).2]
  · rintro ⟨a,b⟩ w hw
    rw [← sum_rule hx hw.1,abs_le]
    constructor <;> linarith [a w hw,b w hw]

def pairPeak (X : J → Mat H) := ⨆ p : {w : J → ℝ // prior w}, pairSum X p.val

include hx in
theorem peak_eq : pairPeak X = optimum worst (aggregate X) := by
  have : Nonempty (Test Bool H) := test_exists
  rw [minimax (aggregate_nonneg hx) (compact_aggregate X) (convex_aggregate X)]
  exact iSup_congr fun p => (sum_rule hx p.property.1).symm

theorem common_bounds {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (h : additive X d) :
    pairPeak X - optimum worst (error Y) - d ≤ optimum worst (sim hx hy k) ∧
    optimum worst (sim hx hy k) ≤ pairPeak X + d := by
  have : Nonempty (Test Bool H) := test_exists
  have : Nonempty (Test J H) := test_exists
  rw [peak_eq hx]
  obtain ⟨a,b⟩ := (additive_iff hx).mp h
  obtain ⟨l,r⟩ := worst_bounds hx hy hk
  exact ⟨by linarith [shift_worst (aggregate_nonneg hx) b],r.trans (shift_worst (error_nonneg hx) a)⟩

end Pair
end MultipleDecisions
