import QuantumCommon.SpanMerge
import QuantumCommon.SpanPrefix

/-! A common support intersection can be specified by at most its codimension
in many labels. Orthogonal pairs thus have small certificates. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module
variable {τ ι ο : Type} [Fintype ι] [Fintype ο]

def jointSpace (Y : τ → Matrix ο ο ℂ) (S : Set τ) : Submodule ℂ (ο → ℂ) where
  carrier := {v | InCommon Y S v}
  add_mem' := fun h g i hi => Submodule.add_mem _ (h i hi) (g i hi)
  zero_mem' := fun _ _ => Submodule.zero_mem _
  smul_mem' := fun r _ h i hi => Submodule.smul_mem _ r (h i hi)

theorem joint_mono (Y : τ → Matrix ο ο ℂ) {U S : Set τ} (h : U ⊆ S) :
    jointSpace Y S ≤ jointSpace Y U := fun _ hv i hi => hv i (h hi)

/-- A strict decrease of dimension pays for each selected row. -/
theorem joint_compress_from (Y : τ → Matrix ο ο ℂ) (S : Set τ)
  (k : ℕ) (T : Set τ) (hT : T ⊆ S) (hfin : T.Finite)
    (hn : finrank ℂ (jointSpace Y T) ≤ k) :
    ∃ U ⊆ S, U.Finite ∧ jointSpace Y U = jointSpace Y S ∧
      U.ncard + finrank ℂ (jointSpace Y S) ≤ T.ncard + k := by
  induction k generalizing T with
  | _ =>
    by_cases he : jointSpace Y T ≤ jointSpace Y S
    · have h := le_antisymm he (joint_mono Y hT)
      exact ⟨T,hT,hfin,h,Nat.add_le_add_left (h ▸ hn) _⟩
    · have hex : ∃ i ∈ S, jointSpace Y (insert i T) < jointSpace Y T := by
        by_contra! hc
        apply he
        intro v hv i hi
        have hlt : ¬ jointSpace Y (insert i T) < jointSpace Y T := hc i hi
        have hsub : jointSpace Y (insert i T) ≤ jointSpace Y T :=
          joint_mono Y (Set.subset_insert i T)
        have heq := hsub.eq_of_not_lt hlt
        have hm : v ∈ jointSpace Y (insert i T) := heq.symm ▸ hv
        exact hm i (Set.mem_insert _ _)
      obtain ⟨i,hi,hlt⟩ := hex
      have hdec := Submodule.finrank_lt_finrank_of_lt hlt
      first
      | omega
      | rename_i k ih
        obtain ⟨U,hU,hf,hj,hsmall⟩ :=
          ih (insert i T) (Set.insert_subset hi hT) (hfin.insert i) (by omega)
        exact ⟨U,hU,hf,hj,by have := Set.ncard_insert_le i T; omega⟩

theorem joint_compress (Y : τ → Matrix ο ο ℂ) (S : Set τ) :
    ∃ U ⊆ S, U.Finite ∧ jointSpace Y U = jointSpace Y S ∧
      U.ncard + finrank ℂ (jointSpace Y S) ≤ Fintype.card ο := by
  have h0 := (jointSpace Y ∅).finrank_le
  rw [Module.finrank_pi] at h0
  simpa using joint_compress_from Y S _ ∅ (Set.empty_subset S) Set.finite_empty h0

theorem compressed_bad_pair {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {r k : ℕ} (hr : 2*r ≤ k)
    (hcomp : ∀ S : Set τ, ∃ U ⊆ S, U.Finite ∧ jointSpace Y U = jointSpace Y S ∧
      U.ncard ≤ k ∧ (U.ncard ≤ r ∨ jointSpace Y S = ⊥))
    {S T : Set τ} (hx : Crosses X S T) (hy : ¬ Crosses Y S T) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.Finite ∧ V.Finite ∧
      U.ncard + V.ncard ≤ k ∧
      Crosses X U V ∧ ¬ Crosses Y U V := by
  obtain ⟨U,hu,huf,heu,hnu,hu'⟩ := hcomp S
  obtain ⟨V,hv,hvf,hev,hnv,hv'⟩ := hcomp T
  by_cases hs : jointSpace Y S = ⊥
  · refine ⟨U,hu,∅,Set.empty_subset _,huf,Set.finite_empty,?_,
      crosses_weaken hx hu (Set.empty_subset _),?_⟩
    · rw [Set.ncard_empty]
      omega
    · rintro ⟨u,v,h,_,hne⟩
      have hm : u ∈ jointSpace Y U := h
      rw [heu,hs,Submodule.mem_bot] at hm
      exact hne (by simp [hm])
  by_cases ht : jointSpace Y T = ⊥
  · refine ⟨∅,Set.empty_subset _,V,hv,Set.finite_empty,hvf,?_,
      crosses_weaken hx (Set.empty_subset _) hv,?_⟩
    · rw [Set.ncard_empty]
      omega
    · rintro ⟨u,v,_,h,hne⟩
      have hm : v ∈ jointSpace Y V := h
      rw [hev,ht,Submodule.mem_bot] at hm
      exact hne (by simp [hm])
  have hua := hu'.resolve_right hs
  have hva := hv'.resolve_right ht
  refine ⟨U,hu,V,hv,huf,hvf,by omega,crosses_weaken hx hu hv,?_⟩
  rintro ⟨u,v,ha,hb,hne⟩
  apply hy
  refine ⟨u,v,?_,?_,hne⟩
  · change u ∈ jointSpace Y S
    rw [← heu]
    exact ha
  · change v ∈ jointSpace Y T
    rw [← hev]
    exact hb

theorem support_restriction (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) 
    {k : ℕ} (hk : 2 ≤ k)
    (hbound : (∀ S T : Set τ, S.Finite → T.Finite → S.ncard + T.ncard ≤ k →
      Crosses X S T → Crosses Y S T) → ∀ S T, Crosses X S T → Crosses Y S T) :
    SupportTests X Y ↔ ∀ U : Set τ, U.Finite →
      U.ncard ≤ k →
      SupportTests (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  refine ⟨fun h U _ _ => support_tests_pullback h Subtype.val,?_⟩
  intro h
  have two (i j : τ) : SupportTests (fun k : ↥({i,j} : Set τ) => X k)
      (fun k : ↥({i,j} : Set τ) => Y k) := by
    apply h
    · exact (Set.finite_singleton _).insert _
    · have hlt := Set.ncard_insert_le i ({j} : Set τ)
      rw [Set.ncard_singleton] at hlt
      omega
  refine ⟨fun i j => (two i j).1 ⟨i,by simp⟩ ⟨j,by simp⟩,
    fun i j => (two i j).2.1 ⟨i,by simp⟩ ⟨j,by simp⟩,?_⟩
  apply hbound
  intro S T hS hT hcard hx
  let U := S ∪ T
  have hle : U.ncard ≤ k := by
    have := Set.ncard_union_le S T
    unfold U
    omega
  let e : ↥U → τ := Subtype.val
  have hs : e '' (e ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inl hi⟩,rfl⟩)
  have ht : e '' (e ⁻¹' T) = T :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inr hi⟩,rfl⟩)
  have hxy := (h U (hS.union hT) hle).2.2 (e ⁻¹' S) (e ⁻¹' T)
  have h1 := crosses_image X e (e ⁻¹' S) (e ⁻¹' T)
  have h2 := crosses_image Y e (e ⁻¹' S) (e ⁻¹' T)
  rw [hs,ht] at h1 h2
  exact h2.mp (hxy (h1.mpr hx))


/-- A failed crossing test has a witness using at most d labels when one
target intersection vanishes, or at most d−1 on each side otherwise. -/
theorem small_bad_pair {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {S T : Set τ} (hx : Crosses X S T) (hy : ¬ Crosses Y S T) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.Finite ∧ V.Finite ∧
      U.ncard + V.ncard ≤ max (Fintype.card ο) (2 * Fintype.card ο - 2) ∧
      Crosses X U V ∧ ¬ Crosses Y U V := by
  refine compressed_bad_pair (r := Fintype.card ο - 1) (by omega) ?_ hx hy
  intro A
  obtain ⟨U,hu,hf,he,hc⟩ := joint_compress Y A
  refine ⟨U,hu,hf,he,by omega,?_⟩
  by_cases hm : finrank ℂ (jointSpace Y A) = 0
  · exact Or.inr (Submodule.finrank_eq_zero.mp hm)
  · exact Or.inl (by omega)

theorem small_cross_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    (∀ S T, Crosses X S T → Crosses Y S T) ↔
    (∀ S T : Set τ, S.Finite → T.Finite →
      S.ncard + T.ncard ≤ max (Fintype.card ο) (2 * Fintype.card ο - 2) →
      Crosses X S T → Crosses Y S T) := by
  refine ⟨fun hc S T _ _ _ => hc S T,?_⟩
  intro h S T hx
  by_contra hy
  obtain ⟨U,_,V,_,hu,hv,hsmall,hc,hn⟩ := small_bad_pair hx hy
  exact hn (h U V hu hv hsmall hc)

/-- It suffices to test the induced experiments on small sets of labels. -/
theorem small_support_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    SupportTests X Y ↔ ∀ U : Set τ, U.Finite →
      U.ncard ≤ max 2 (2 * Fintype.card ο - 2) →
      SupportTests (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  refine support_restriction X Y (by omega) ?_
  intro hb
  apply (small_cross_iff X Y).mpr
  intro S T hs ht hle
  exact hb S T hs ht (by omega)

end QuantumCommon

