import CrossBranch
import LayerTransfer

/-! Transfer a block while reserving a fixed number of copies of a second experiment. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory CatalystCenterPetz
open scoped Kronecker Classical

variable {ι I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : ι → Sq I} {W : ι → Sq D}

/-- The reserved length is independent of the output space and of the block. -/
def CrossTransfersAt (X : ι → Sq I) (W : ι → Sq D) (j : ι) (t : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {V : ι → Sq J} {τ : Sq J} {l k : ℕ} {a u : ℝ},
    (∀ i, IsQuantumState (V i)) → IsFaithfulState τ →
    0 < l → 0 < k → plainBlocks X V l k →
    a ∈ Set.Ioo (0:ℝ) 1 → u ∈ Set.Ioo (0:ℝ) 1 → (k:ℝ)*u ≤ 1/2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq I, (∀ i, IsQuantumState (Z i)) → Z j = X j →
      (∀ i, halfTrace (Z i - X i) < δ) →
      (∀ i r, X i = X r → Z i = Z r) →
      (∀ i, InsideRow X j i → InsideRow Z j i) →
      Exact (fun i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (W i) t)
        (fun i => tensorPowerMat (rowLine X j V τ a u i) k)

set_option maxHeartbeats 1000000 in
/-- Rows are merged only when the reserved experiment repeats a state. -/
theorem cross_transfer [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hw : ∀ i, IsQuantumState (W i)) (j : ι)
    (he : ∀ i r, W i = W r → X i = X r)
    (hs : ∀ i, InsideRow W j i ↔ InsideRow X j i) :
    ∃ t : ℕ, 0 < t ∧ CrossTransfersAt X W j t := by
  classical
  let z (i : ι) : Set.range W := ⟨W i,Set.mem_range_self i⟩
  let f (w : Set.range W) : ι := w.2.choose
  have wf (w : Set.range W) : W (f w) = w.val := w.2.choose_spec
  have ew (i) : W (f (z i)) = W i := wf (z i)
  have ex (i) : X (f (z i)) = X i := he _ _ (ew i)
  have hin : Function.Injective (W ∘ f) := by
    intro i r h
    exact Subtype.ext ((wf i).symm.trans (h.trans (wf r)))
  have hw' (w) := hw (f w)
  have hx' (w) := hx (f w)
  have hr (w) : InsideRow (W ∘ f) (z j) w → InsideRow (X ∘ f) (z j) w := by
    simp only [InsideRow,Function.comp_apply,ew,ex]
    exact (hs _).mp
  obtain ⟨t,ht,p⟩ := layer_preparation (X := W ∘ f) hw' hin (z j)
  refine ⟨t,ht,?_⟩
  intro J _ _ _ V τ l k a u hv hτ hl hk g ha hu hz
  have ev (i) : V (f (z i)) = V i := plain_identical hx hv hk g (ex i)
  have g' : plainBlocks (X ∘ f) (V ∘ f) l k := by
    obtain ⟨G,hG⟩ := g
    exact ⟨G,fun w => hG (f w)⟩
  obtain ⟨δ,hδ,d⟩ := cross_branch (W := W ∘ f) (X := X ∘ f) (V := V ∘ f)
    hw' hx' (fun w => hv (f w)) (z j) hr hτ hl hk p g' ha hu hz
  refine ⟨δ,hδ,?_⟩
  intro Z ht' hj hd eq rg
  have ez (i) : Z (f (z i)) = Z i := eq _ _ (ex i)
  have hj' : (Z ∘ f) (z j) = (X ∘ f) (z j) := (ez j).trans (hj.trans (ex j).symm)
  have rg' (w) : InsideRow (W ∘ f) (z j) w → InsideRow (Z ∘ f) (z j) w := by
    simp only [InsideRow,Function.comp_apply,ew,ez]
    exact fun h => rg _ ((hs _).mp h)
  obtain ⟨F,hF⟩ := d (Z ∘ f) (fun w => ht' (f w)) hj' (fun w => hd (f w)) rg'
  refine ⟨F,fun i => ?_⟩
  have h : InsideRow (W ∘ f) (z j) (z i) ↔ InsideRow X j i := by
    simp only [InsideRow,Function.comp_apply,ew]
    exact hs i
  simpa only [Function.comp_apply,ez,ew,ev,rowLine,layerRow,h] using hF (z i)

end QuantumCommon
