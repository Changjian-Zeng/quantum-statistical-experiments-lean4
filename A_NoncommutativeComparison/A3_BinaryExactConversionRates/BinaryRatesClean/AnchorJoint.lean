import Mathlib

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E]
    {ι : Type*} {K : Set E}

theorem joint_fixed_of (nk : K.Nonempty) (ck : IsCompact K) (vk : Convex ℝ K)
    (T : ι → E →ₗ[ℝ] E) (u : E →ₗ[ℝ] ℝ)
    (ct : ∀ i, Continuous (T i)) (cu : Continuous u)
    (one : ∀ x ∈ K, u x = 1)
    (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (stay : ∀ i, ∀ x ∈ K, (1 + u (T i x))⁻¹ • (x + T i x) ∈ K)
    (pick : ∀ F : Set E, F ⊆ K → F.Nonempty → IsCompact F → Convex ℝ F →
      ∀ i, (∀ x ∈ F, (1 + u (T i x))⁻¹ • (x + T i x) ∈ F) →
      ∃ x ∈ F, T i x = u (T i x) • x) :
    ∃ x ∈ K, ∀ i, T i x = u (T i x) • x := by
  classical
  let D (i : ι) := {x : E | T i x = u (T i x) • x}
  have cl (i : ι) : IsClosed (D i) :=
    isClosed_eq (ct i) ((cu.comp (ct i)).smul continuous_id)
  have aux (s : Finset ι) : ∃ F : Set E, F ⊆ K ∧ F.Nonempty ∧ IsCompact F ∧ Convex ℝ F ∧
      (∀ i, ∀ x ∈ F, (1 + u (T i x))⁻¹ • (x + T i x) ∈ F) ∧
      ∀ i ∈ s, F ⊆ D i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨K,Subset.rfl,nk,ck,vk,stay,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F,f,n,c,v,k,g⟩ := ih
      obtain ⟨x,hx,h⟩ := pick F f n c v i (k i)
      let a := u (T i x)
      let L := {y : E | T i y = a • y}
      have co : Convex ℝ L := by
        intro y hy z hz b d _ _ _
        change T i y = a • y at hy
        change T i z = a • z at hz
        change T i _ = a • _
        rw [map_add,map_smul,map_smul,hy,hz,smul_add a,smul_comm b a,smul_comm d a]
      have cc : IsClosed L := isClosed_eq (ct i) (continuous_const.smul continuous_id)
      refine ⟨F ∩ L,fun y hy => f hy.1,⟨x,hx,h⟩,c.inter_right cc,v.inter co,?_,?_⟩
      · rintro j y ⟨hy,e⟩
        refine ⟨k j y hy,?_⟩
        change T i y = a • y at e
        change T i _ = a • _
        rw [map_smul,map_add,comm i j,e,map_smul,← smul_add,smul_comm]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|jj
      · rintro y ⟨hy,e⟩
        change T _ y = a • y at e
        have eq : u y = 1 := one y (f hy)
        change T _ y = u _ • y
        rw [e,map_smul,eq,smul_eq_mul,mul_one]
      exact fun y hy => g j jj hy.1
  have fip (s : Finset ι) : (K ∩ ⋂ i ∈ s, D i).Nonempty := by
    obtain ⟨F,f,⟨x,hx⟩,_,_,_,g⟩ := aux s
    exact ⟨x,f hx,mem_iInter₂.mpr fun i hi => g i hi hx⟩
  obtain ⟨x,hx,h⟩ := ck.inter_iInter_nonempty D cl fip
  exact ⟨x,hx,mem_iInter.mp h⟩

end AnchorRates
#print axioms AnchorRates.joint_fixed_of
