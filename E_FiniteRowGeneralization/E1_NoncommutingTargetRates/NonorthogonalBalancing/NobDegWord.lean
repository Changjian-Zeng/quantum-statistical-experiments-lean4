import NobDegBasis
import NobDegLaw

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def activeSlots (o : D × D) (w : Fin m → D × D) : Finset (Fin m) :=
  univ.filter (fun j => w j ≠ o)

omit [Fintype D] in
theorem active_subset (s : Finset (Fin m)) (o : D × D) (w : Fin m → D × D) :
    activeSlots o w ⊆ s ↔ ∀ j ∉ s, w j = o := by
  simp only [activeSlots,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  exact forall_congr' (fun _ => not_imp_comm)

omit [Fintype D] in
theorem word_embeds (U : D × D → Sq D) (o : D × D) (ho : U o = 1)
    (s : Finset (Fin m)) (w : Fin m → D × D) (hs : activeSlots o w ⊆ s) :
    slotEmbed s (wordSystem U (fun j : s => w j.val)) = wordSystem U w := by
  have hz := (active_subset s o w).mp hs
  ext x y
  simp only [slotEmbed,Matrix.of_apply,wordSystem]
  split
  · rename_i hc
    rw [← Finset.prod_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl)
      (fun j => U (w j) (x j) (y j))]
    exact Finset.prod_subset (Finset.subset_univ s) (fun j _ hj => by simp [hz j hj,ho,hc j hj])
  rename_i hc
  push Not at hc
  obtain ⟨j,hj,hne⟩ := hc
  symm
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz j hj,ho,hne])

omit [Fintype D] in
theorem word_local (U : D × D → Sq D) (o : D × D) (ho : U o = 1)
    (s : Finset (Fin m)) (w : s → D × D) :
    ∃ y : Fin m → D × D, activeSlots o y ⊆ s ∧
      slotEmbed s (wordSystem U w) = wordSystem U y := by
  let y := slotInsert s (fun _ => o) w
  have h : activeSlots o y ⊆ s := (active_subset _ _ _).mpr
    fun j hj => by simp [y,slotInsert,hj]
  refine ⟨y,h,?_⟩
  simpa only [y,insert_restrict] using word_embeds U o ho s y h

theorem active_fiber (o : D × D) (s : Finset (Fin m)) :
    (univ.filter (fun w : Fin m → D × D => activeSlots o w = s)).card ≤
      (Fintype.card D ^ s.card) ^ 2 := by
  have hmain : (univ.filter (fun w : Fin m → D × D => activeSlots o w = s)).card ≤
      (univ : Finset (s → D × D)).card := by
    apply Finset.card_le_card_of_injOn (fun w j => w j.val)
    · exact fun _ _ => Finset.mem_univ _
    intro x hx y hy he
    have h (u : Fin m → D × D) (hu : u ∈ univ.filter (fun w => activeSlots o w = s)) :
        ∀ j ∉ s, u j = o :=
      (active_subset s o u).mp (Finset.mem_filter.mp hu).2.le
    funext j
    by_cases hj : j ∈ s
    · exact congrFun he ⟨j,hj⟩
    rw [h x hx j hj,h y hy j hj]
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,
    pow_two,mul_pow] using hmain

end NonorthogonalBalancing
