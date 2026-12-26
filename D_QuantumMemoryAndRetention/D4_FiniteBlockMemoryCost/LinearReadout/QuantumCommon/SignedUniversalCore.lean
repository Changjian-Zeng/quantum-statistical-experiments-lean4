import QuantumCommon.CriticalFamily
import QuantumCommon.SignedCommon

/-! Local crossing tests as generators of all crossing tests. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {k : ℕ}

def BelowRow (X : τ → Matrix ι ι ℂ) (U : Set τ) (i : τ) : Prop :=
  ∃ j ∈ U, LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin

def SmallEdge (X : τ → Matrix ι ι ℂ) (k : ℕ) (U V : Set τ) : Prop :=
  (U ∪ V).ncard ≤ k ∧ Crosses X U V

def GeneratedCross (X : τ → Matrix ι ι ℂ) (k : ℕ) (S T : Set τ) : Prop :=
  ∃ U V, SmallEdge X k U V ∧ (∀ i ∈ S, BelowRow X U i) ∧ ∀ i ∈ T, BelowRow X V i

def GeneratesCrossings (X : τ → Matrix ι ι ℂ) (k : ℕ) : Prop :=
  ∀ S T, Crosses X S T → GeneratedCross X k S T

theorem SmallEdge.clique {U V : Set τ} (h : SmallEdge X k U V) :
    ∀ A ∈ ({U,V} : Set (Set τ)), ∀ B ∈ ({U,V} : Set (Set τ)), SmallEdge X k A B := by
  have h₀ := h
  obtain ⟨hk,v,w,hv,hw,hn⟩ := h
  have hl : SmallEdge X k U U := by
    refine ⟨?_,(crosses_self X U).mpr ⟨v,hv,fun he => hn (by simp [he])⟩⟩
    rw [Set.union_self]
    exact (Set.ncard_le_ncard Set.subset_union_left).trans hk
  have hr : SmallEdge X k V V := by
    refine ⟨?_,(crosses_self X V).mpr ⟨w,hw,fun he => hn (by simp [he])⟩⟩
    rw [Set.union_self]
    exact (Set.ncard_le_ncard Set.subset_union_right).trans hk
  have hsym : SmallEdge X k V U := by
    refine ⟨by rw [Set.union_comm];exact hk,w,v,hw,hv,fun he => hn ?_⟩
    rw [star_dotProduct,he,star_zero]
  intro A ha B hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> assumption

abbrev EdgeCoords (τ : Type) := Set τ × Set τ

def EdgeSpace (X : τ → Matrix ι ι ℂ) (k : ℕ) (i : τ) :
    Submodule ℂ (EdgeCoords τ → ℂ) where
  carrier := {x | (∀ U V, ¬ SmallEdge X k U V → x (U,V) = 0) ∧
    (∀ U V, SmallEdge X k U V → 2 * x (U,V) = x (U,U) + x (V,V)) ∧
    (∀ U, ¬ BelowRow X U i → x (U,U) = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    refine ⟨fun U V h => by simp [hx U V h,hy U V h],?_,
      fun U h => by simp [hx'' U h,hy'' U h]⟩
    intro U V h
    simp only [Pi.add_apply,mul_add,hx' U V h,hy' U V h]
    ring
  smul_mem' := by
    rintro c x ⟨hx,hx',hx''⟩
    refine ⟨fun U V h => by simp [hx U V h],?_,fun U h => by simp [hx'' U h]⟩
    intro U V h
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm,hx' U V h,mul_add]

omit [Fintype τ] in
theorem edge_space_mono {i j : τ} (h : LinearMap.range (X i).mulVecLin ≤
    LinearMap.range (X j).mulVecLin) : EdgeSpace X k i ≤ EdgeSpace X k j := by
  rintro x ⟨h1,h2,h3⟩
  refine ⟨h1,h2,fun U hu => h3 U ?_⟩
  rintro ⟨a,ha,hle⟩
  exact hu ⟨a,ha,hle.trans h⟩

open scoped Classical ComplexOrder
noncomputable def edgeVec (X : τ → Matrix ι ι ℂ) (k : ℕ) (A : Set τ) :
    EdgeCoords τ → ℂ :=
  fun e => if SmallEdge X k e.1 e.2 then
    (if e.1 = A then 1 else 0) + (if e.2 = A then 1 else 0) else 0

theorem edgeVec_mem {i : τ} {A : Set τ} (h : BelowRow X A i) :
    edgeVec X k A ∈ EdgeSpace X k i := by
  refine ⟨fun U V hn => by simp [edgeVec,hn],?_,?_⟩
  · intro U V h
    have hu := h.clique U (by simp) U (by simp)
    have hv := h.clique V (by simp) V (by simp)
    simp only [edgeVec,h,hu,hv,ite_true]
    ring
  · intro U hu
    have hn : U ≠ A := fun he => hu (he.symm ▸ h)
    simp [edgeVec,hn]

theorem edgeVec_cross {U V : Set τ} (h : SmallEdge X k U V) :
    star (edgeVec X k U) ⬝ᵥ edgeVec X k V ≠ 0 := by
  apply ne_of_gt
  have hp (A : Set τ) (e : EdgeCoords τ) : 0 ≤ edgeVec X k A e := by
    unfold edgeVec
    split_ifs <;> norm_num
  have hs (A : Set τ) (e : EdgeCoords τ) : star (edgeVec X k A e) = edgeVec X k A e := by
    unfold edgeVec
    split_ifs <;> simp
  apply Finset.sum_pos'
  · intro e _
    rw [Pi.star_apply,hs]
    exact mul_nonneg (hp U e) (hp V e)
  · refine ⟨(U,V),Finset.mem_univ _,?_⟩
    rw [Pi.star_apply,hs]
    apply mul_pos
    · simp only [edgeVec,h,ite_true]
      split_ifs <;> norm_num
    · simp only [edgeVec,h,ite_true]
      split_ifs <;> norm_num

end QuantumCommon
