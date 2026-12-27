import OuterComparison.OuterBlocks
import OuterComparison.OuterPowerDisjoint

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def OuterDisjoint (X : τ → Sq I) (P : Sq I) : Prop :=
  ∀ i j, i ≠ j → outerPart P X i * outerPart P X j = 0

theorem outer_disjoint_words (hx : ∀ i, IsQuantumState (X i)) (hp : OuterProjection (X o) P)
    (d : OuterDisjoint X P) (n : ℕ) :
    OuterDisjoint (outerWords X n) (outerPower P n) :=
  fun i j e => outer_power_disjoint (hx o) hp (hx i) (hx j) (d i j e) n

theorem outer_disjoint_frame (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    OuterFrame X Y o P Q := by
  refine ⟨h.input,h.target,h.sourceProjection,h.targetProjection,?_,h.interior⟩
  intro i j
  by_cases e : i = j
  · exact Or.inr (by rw [e])
  exact Or.inl (d i j e)

omit [DecidableEq I] in
theorem outer_disjoint_classes (d : OuterDisjoint X P) :
    OuterClasses (outerPart P X) id :=
  ⟨fun i j e => by rw [show i = j from e],d⟩

theorem outer_common_nested (o : τ) (h : OuterReturn X Y) : OuterNested X o Y := by
  obtain ⟨H,f,a,K,hk,hs,t⟩ := h
  exact ⟨H,f,a,K,hk,fun i => domain_of_range (hk i).1 (hk o).1 (hs i o).le,t⟩

theorem outer_disjoint_test [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    Exact X Y ↔ OuterNested X o Y := by
  refine ⟨fun s => outer_common_nested o (outer_exact_return o h.input s),fun s => ?_⟩
  have m := outer_disjoint_frame h d
  apply outer_group_exact m (outer_disjoint_classes d)
  refine ⟨(outer_nested_test h).mp s,?_⟩
  intro i j e
  have k : i = j := by by_contra ne; exact e (d i j ne)
  rw [k]

theorem outer_disjoint_gap [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    ∃ Z : τ → Sq J, ∃ hz : ∀ i, IsQuantumState (Z i), Z o = Y o ∧ Exact X Z ∧
      ∀ i, traceDist (Z i) (Y i) (hz i).1.1 (h.target i).1.1 = outerGap X Y P Q i := by
  classical
  obtain ⟨Z,hz,e,t,b⟩ := outer_gap_attained h
  have s : OuterNested X o Z :=
    ⟨τ,inferInstance,inferInstance,outerRegister id o,outer_register_state id o,
      outer_register_cover id o,t⟩
  have a := outer_nested_allocation h
  obtain ⟨F,hf,v⟩ := outer_candidate_improve a hz e s
  have k : Exact X (outerCandidate X Y o P id F) :=
    outer_group_measure (outer_disjoint_frame h d) (outer_disjoint_classes d) hf
  have z := outer_candidate_state a hf
  have u := outer_candidate_origin a F
  have l := outer_gap_lower h.input h.target h.sourceProjection h.targetProjection z u (a.prepare F hf)
  exact ⟨_,z,u,k,fun i => le_antisymm ((v i).trans_eq (b i)) (l i)⟩

def outerCommonBlocks (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  OuterReturn (outerWords X n) (outerWords Y m)

theorem outer_disjoint_blocks [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    plainBlocks X Y = outerBlocks X Y o ∧
    plainBlocks X Y = outerCommonBlocks X Y ∧
    ∀ n m : ℕ, plainBlocks X Y n m ↔ ∀ i, outerInside P X i ^ n ≤ outerInside Q Y i ^ m := by
  have a (n) := outer_disjoint_words h.input h.sourceProjection d n
  have e : plainBlocks X Y = outerBlocks X Y o :=
    funext fun n => funext fun m => propext (outer_disjoint_test (outer_words_rows h n m) (a n))
  exact ⟨e,funext fun n => funext fun m => propext
    (outer_group_criterion (outer_disjoint_frame (outer_words_rows h n m) (a n))).1,
    fun n m => by rw [e]; exact outer_blocks_test h n m⟩

theorem outer_disjoint_rate [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P)
    {t : ℝ} (ht : 0 ≤ t) :
    (EventuallyFloor (plainBlocks X Y) t ↔ OuterSlopes (outerInside P X) (outerInside Q Y) t) ∧
    ((∀ n : ℕ, 0 < n → plainBlocks X Y n ⌊t * n⌋₊) ↔
      OuterSlopes (outerInside P X) (outerInside Q Y) t) := by
  rw [(outer_disjoint_blocks h d).1]
  exact outer_rates h ht

end QuantumCommon
