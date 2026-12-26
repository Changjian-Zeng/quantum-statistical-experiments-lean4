import QuantumCommon.ArcAlphabet
import QuantumCommon.ArcRootLift

/-! Restriction to a common basis of pairs of rows preserves each
individual candidate channel, even over an infinite index set. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Sq I} {N : Sq J} {p D : ℝ} {S : StarSubalgebra ℂ (Sq I)}
    {R : StarSubalgebra ℂ (Sq J)} {X : τ → Sq I} {Y : τ → Sq J}

theorem arcRows (u : τ) (hx : ∀ i, IsQuantumState (X i)) (Y : τ → Sq J) :
    ∃ m : ℕ, 0 < m ∧ m ≤ arcBound I J ∧ ∃ e : Fin m → τ,
      (∀ T : CPTPMap I J, (∀ j, T.apply (X (e j)) = Y (e j)) ↔ ∀ i, T.apply (X i) = Y i) ∧
      (∀ T : CPTPMap J I, (∀ j, T.apply (Y (e j)) = X (e j)) ↔ ∀ i, T.apply (Y i) = X i) := by
  let w := fun i => (X i,Y i)
  let W := Submodule.span ℂ (Set.range w)
  have hn : w u ≠ 0 := by
    intro e
    have z : X u = 0 := congrArg Prod.fst e
    have eq := (hx u).2
    rw [z,trace_zero] at eq
    exact zero_ne_one eq
  have hv (i : τ) : w i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have ha : 0 < finrank ℂ W := (Module.finrank_pos_iff_of_free ℂ W).mpr
    ⟨⟨⟨_,hv u⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range w)
  change ∀ j, ∃ i, w i = f j at hf
  choose e he using hf
  have hd : finrank ℂ (Sq I × Sq J) = arcBound I J := by
    simp [Sq,arcBound,Module.finrank_matrix,sq]
  have test {Z : Type} [AddCommGroup Z] [Module ℂ Z] (L : Sq I × Sq J →ₗ[ℂ] Z)
      (h : ∀ j, L (w (e j)) = 0) (i : τ) : L (w i) = 0 := by
    have hz : W ≤ LinearMap.ker L := by
      change Submodule.span ℂ (Set.range w) ≤ _
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (he j ▸ h j)
    exact LinearMap.mem_ker.mp (hz (hv i))
  refine ⟨_,ha,(Submodule.finrank_le _).trans hd.le,e,?_,?_⟩
  · intro T
    refine ⟨fun h i => sub_eq_zero.mp ?_,fun h j => h _⟩
    exact test (T.toLinearMap.comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _)
      (fun j => sub_eq_zero.mpr (h j)) i
  · intro T
    refine ⟨fun h i => sub_eq_zero.mp ?_,fun h j => h _⟩
    exact test (T.toLinearMap.comp (LinearMap.snd ℂ _ _) - LinearMap.fst ℂ _ _)
      (fun j => sub_eq_zero.mpr (h j)) i

theorem arcRows_exact (u : τ) (hx : ∀ i, IsQuantumState (X i)) (Y : τ → Sq J) :
    ∃ m : ℕ, 0 < m ∧ m ≤ arcBound I J ∧ ∃ e : Fin m → τ,
      (Exact (X ∘ e) (Y ∘ e) ↔ Exact X Y) ∧ (Exact (Y ∘ e) (X ∘ e) ↔ Exact Y X) := by
  obtain ⟨m,hm,hd,e,h,g⟩ := arcRows u hx Y
  exact ⟨m,hm,hd,e,exists_congr h,exists_congr g⟩

end QuantumCommon
