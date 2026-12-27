import OuterComparison.OuterLimit
import OuterComparison.OuterBinary

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

noncomputable def outerCap (u v : ℝ) := if v = 0 then (0 : ℝ) else Real.log u / Real.log v

theorem outer_cap_test {u v : τ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    OuterSlopes u v t ↔ ∀ i, 0 < u i → v i < 1 → t ≤ outerCap (u i) (v i) := by
  constructor
  · intro h i a b
    rcases h i with e|e|e|⟨_,p,_,k⟩
    · rw [e,outerCap]
      split
      · exact le_rfl
      · exact div_nonneg_of_nonpos (Real.log_nonpos (hu i).1 (hu i).2)
          (Real.log_nonpos (hv i).1 (hv i).2)
    · exact (a.ne' e).elim
    · exact (b.ne e).elim
    · rwa [outerCap,ite_eq_right p.ne']
  · intro h i
    rcases (hu i).1.eq_or_lt with e | a
    · exact Or.inr (Or.inl e.symm)
    rcases (hv i).2.eq_or_lt with e | b
    · exact Or.inr (Or.inr (Or.inl e))
    have k := h i a b
    rcases (hv i).1.eq_or_lt with e | p
    · rw [outerCap,ite_eq_left e.symm] at k
      exact Or.inl (le_antisymm k ht)
    rw [outerCap,ite_eq_right p.ne'] at k
    exact Or.inr (Or.inr (Or.inr ⟨a,p,b,k⟩))

theorem outer_rate_maximum [Fintype τ] (h : OuterRows X Y o P Q)
    (d : OuterDisjoint X P) :
    ((∀ i, outerInside P X i = 0 ∨ outerInside Q Y i = 1) ∧
      ∀ t : ℝ, 0 ≤ t → EventuallyFloor (plainBlocks X Y) t) ∨
    (∃ i, 0 < outerInside P X i ∧ outerInside Q Y i < 1 ∧
      IsGreatest (eventualRates (plainBlocks X Y))
        (outerCap (outerInside P X i) (outerInside Q Y i)) ∧
      IsLUB (blockSlopes (plainBlocks X Y))
        (outerCap (outerInside P X i) (outerInside Q Y i))) := by
  classical
  have x := outer_inside_range h.input h.sourceProjection
  have y := outer_inside_range h.target h.targetProjection
  by_cases e : ∀ i, outerInside P X i = 0 ∨ outerInside Q Y i = 1
  · exact Or.inl ⟨e,fun _ ht => (outer_disjoint_rate h d ht).1.mpr (fun i =>
      Or.inr ((e i).imp_right Or.inl))⟩
  right
  push Not at e
  obtain ⟨j,a,b⟩ := e
  let s := Finset.univ.filter (fun i => 0 < outerInside P X i ∧ outerInside Q Y i < 1)
  let f (i : τ) := outerCap (outerInside P X i) (outerInside Q Y i)
  have jmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (x j).1 (Ne.symm a),lt_of_le_of_ne (y j).2 b⟩
  obtain ⟨i,hi,k⟩ := Finset.exists_min_image s f ⟨j,jmem⟩
  obtain ⟨_,u,v⟩ := Finset.mem_filter.mp hi
  have p : 0 ≤ f i := by
    unfold f outerCap
    split
    · exact le_rfl
    · exact div_nonneg_of_nonpos (Real.log_nonpos (x i).1 (x i).2)
        (Real.log_nonpos (y i).1 (y i).2)
  have g : IsGreatest (eventualRates (plainBlocks X Y)) (f i) := by
    refine ⟨⟨p,(outer_disjoint_rate h d p).1.mpr ((outer_cap_test x y p).mpr ?_)⟩,?_⟩
    · intro l hl bl
      exact k l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,bl⟩)
    · rintro t ⟨ht,ht'⟩
      exact (outer_cap_test x y ht).mp ((outer_disjoint_rate h d ht).1.mp ht') i u v
  refine ⟨i,u,v,g,?_⟩
  unfold IsLUB
  rw [plain_upper_eq X Y h.input h.target]
  exact g.isLUB

theorem outer_unit_floor (X : τ → Sq I) (Y : τ → Sq J) :
    EventuallyFloor (plainBlocks X Y) 1 ↔ ∃ N : ℕ, ∀ n ≥ N, plainBlocks X Y n n := by
  simp only [EventuallyFloor,one_mul,Nat.floor_natCast]

/-- On this singular class the unperturbed endpoint is attained.
All perturbations in the statements are made on one copy. -/
theorem outer_anchor_equivalence [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    (Exact X Y ↔ ∀ i, outerMass Q Y i ≤ outerMass P X i) ∧
    (Exact X Y ↔ OuterReturn X Y) ∧
    (Exact X Y ↔ ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y h.target o ε) ∧
    (Exact X Y ↔ ∀ n : ℕ, 0 < n → plainBlocks X Y n n) ∧
    (Exact X Y ↔ ∃ N : ℕ, ∀ n ≥ N, plainBlocks X Y n n) ∧
    (Exact X Y ↔ ∀ ε : ℝ, 0 < ε → NearPlain X Y h.target o ε) := by
  have a := (outer_disjoint_test h d).trans (outer_nested_test h)
  have f := outer_group_criterion (outer_disjoint_frame h d)
  have k := outer_disjoint_rate h d (t := 1) zero_le_one
  have e : (∀ n : ℕ, 0 < n → plainBlocks X Y n n) ↔
      (∃ N : ℕ, ∀ n ≥ N, plainBlocks X Y n n) := by
    have q := k.2.trans (k.1.symm.trans (outer_unit_floor X Y))
    simpa only [one_mul,Nat.floor_natCast] using q
  have u : Exact X Y ↔ ∀ n : ℕ, 0 < n → plainBlocks X Y n n := by
    constructor
    · intro t n _
      apply ((outer_disjoint_blocks h d).2.2 n n).mpr
      intro i
      exact pow_le_pow_left₀ (outer_inside_range h.input h.sourceProjection i).1
        (sub_le_sub_left (a.mp t i) _) n
    · intro t
      apply a.mpr
      intro i
      have w := ((outer_disjoint_blocks h d).2.2 1 1).mp (t 1 zero_lt_one) i
      rwa [pow_one,pow_one,outerInside,outerInside,sub_le_sub_iff_left] at w
  have b := outer_plain_near h d (t := 1) zero_le_one
  simp only [outer_unit_floor] at b
  exact ⟨a,f.1,f.2.1,u,u.trans e,(u.trans e).trans b.symm⟩

end QuantumCommon
