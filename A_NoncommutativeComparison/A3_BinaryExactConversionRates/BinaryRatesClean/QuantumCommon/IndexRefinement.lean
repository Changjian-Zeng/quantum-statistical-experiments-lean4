import QuantumCommon.IndexAmplify
import QuantumCommon.IndexOrderBitCover
import QuantumCommon.IndexOrderRateMinimum
import Mathlib.Logic.Equiv.Option

/-! The direction of comparison reverses the containment of the
corresponding support requirements. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {E H : Type} {R : E → Set τ} {S : H → Set τ} {n m : ℕ}

def IndexDominates (R : E → Set τ) (S : H → Set τ) : Prop :=
  ∀ b, ∃ a, S b ⊆ R a

theorem indexAcross_mono (hr : IndexDominates R S) (h : indexAcross R X Y n m) :
    indexAcross S X Y n m := by
  rcases h with h | ⟨K,f,d,D,hd,hc,h⟩
  · exact Or.inl h
  refine Or.inr ⟨K,f,d,D,hd,fun b => ?_,h⟩
  obtain ⟨a,ha⟩ := hr b
  obtain ⟨C,hp,ht,hb⟩ := hc a
  exact ⟨C,hp,ht,fun j => hb ⟨j.val,ha j.property⟩⟩

theorem indexAcross_mono_rates (hr : IndexDominates R S) :
    eventualRates (indexAcross R X Y) ⊆ eventualRates (indexAcross S X Y) := by
  rintro _ ⟨h,k,hk⟩
  exact ⟨h,k,fun u hu => indexAcross_mono hr (hk u hu)⟩

theorem indexCovered_subfamily {σ : Type} (e : σ → τ) (h : indexCovered X Y n m) :
    indexCovered (fun j => X (e j)) (fun j => Y (e j)) n m := by
  rcases h with ⟨T,ht⟩ | ⟨K,f,d,D,hd,⟨C,hp,hc,hu⟩,T,ht⟩
  · exact Or.inl ⟨T,fun j => ht (e j)⟩
  exact Or.inr ⟨K,f,d,fun j => D (e j),fun j => hd (e j),
    ⟨C,hp,hc,fun j => hu (e j)⟩,T,fun j => ht (e j)⟩

theorem indexMissing_edge [Nonempty τ] [Fintype τ]
    (hc : ∀ i, ∃ a, i ∈ R a) (h : ¬ IndexDominates R S) :
    ∃ (b : H) (σ : Type) (_f : Fintype σ) (_d : DecidableEq σ) (_w : Nonempty σ)
      (_e : Option σ ≃ S b), ∀ a, ¬ S b ⊆ R a := by
  classical
  unfold IndexDominates at h
  obtain ⟨b,hn⟩ := not_forall.mp h
  have hb := not_exists.mp hn
  obtain ⟨a,_⟩ := hc (Classical.arbitrary τ)
  obtain ⟨i,hi,_⟩ := Set.not_subset.mp (hb a)
  obtain ⟨a',ha'⟩ := hc i
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (hb a')
  let u : S b := ⟨i,hi⟩
  let v : S b := ⟨j,hj⟩
  have hn : v ≠ u := fun he => hj' ((show j = i from congrArg Subtype.val he).symm ▸ ha')
  exact ⟨b,{w : S b // w ≠ u},inferInstance,inferInstance,⟨⟨v,hn⟩⟩,
    Equiv.optionSubtypeNe u,hb⟩

theorem indexBit_hierarchy (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (K : ℕ) (hK : 0 < K) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
    (∀ i, State (indexBitX (σ := σ) t i)) ∧ (∀ i, State (indexBitY (σ := σ) t i)) ∧
    (∀ n, indexAcross indexBitDelete (indexBitX (σ := σ) t) (indexBitY t) n n ∧
          indexAcross indexBitDelete (indexBitY (σ := σ) t) (indexBitX t) n n) ∧
    (∀ n m, indexCovered (indexBitX (σ := σ) t) (indexBitY t) n m → K*m ≤ n) ∧
    1/(K:ℝ) ∈ upperBounds (eventualRates (indexCovered (indexBitX (σ := σ) t) (indexBitY t))) := by
  obtain ⟨t,ht,h⟩ := indexBit_amplify σ K
  exact ⟨t,ht,fun i => ⟨indexBitX_pos ht i,(indexBitX_state ht i).2⟩,
    fun i => ⟨indexBitY_pos ht i,(indexBitY_state ht i).2⟩,
    indexBit_across t,h,indexGap_upper hK h⟩

end QuantumCommon
