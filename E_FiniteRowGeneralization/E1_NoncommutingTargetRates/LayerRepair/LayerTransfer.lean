import LayerCompatibility
import BranchRepair

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V U : ι → Sq J} {τ : Sq J} {j : ι}

/-- Only the source determines the two support classes. -/
def rowLine (X : ι → Sq I) (j : ι) (V : ι → Sq J) (τ : Sq J) (a u : ℝ) (i : ι) : Sq J :=
  (1-a) • V i + a • layerRow X j (V j) (outerLetter (V j) τ u) i

omit [DecidableEq I] [DecidableEq J] in
theorem row_line_state (X : ι → Sq I) (j : ι) (hv : ∀ i, IsQuantumState (V i))
    (hτ : IsFaithfulState τ) {a u : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    IsQuantumState (rowLine X j V τ a u i) := by
  rw [rowLine,add_comm]
  exact mixture_state (layer_state X j (hv j) hτ hu i) (hv i) ha

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem row_line_anchor (X : ι → Sq I) (j : ι) (V : ι → Sq J) (τ : Sq J) (a u : ℝ) :
    rowLine X j V τ a u j = V j := by
  rw [rowLine,layer_inner (X := X) (j := j) (i := j) _ _ le_rfl,
    ← add_smul,sub_add_cancel,one_smul]

/-- The extra number of source copies is independent of the target
block, the line parameters, and any preliminary target channel. -/
def TransfersAt (X : ι → Sq I) (Y : ι → Sq J) (j : ι) (t : ℕ) : Prop :=
  ∀ {V : ι → Sq J} {τ : Sq J} {l k : ℕ} {a u : ℝ},
    (∀ i, IsQuantumState (V i)) → V j = Y j → IsFaithfulState τ →
    0 < l → 0 < k → plainBlocks Y V l k →
    a ∈ Set.Ioo (0:ℝ) 1 → u ∈ Set.Ioo (0:ℝ) 1 → (k:ℝ)*u ≤ 1/2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
      (∀ i, halfTrace (Z i - Y i) < δ) →
      (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) →
      Exact (fun i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (X i) t)
        (fun i => tensorPowerMat (rowLine X j V τ a u i) k)

set_option maxHeartbeats 1000000 in
theorem layer_transfer [Fintype ι] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : ApproachedByBlocks X Y j) :
    ∃ t : ℕ, 0 < t ∧ TransfersAt X Y j t := by
  classical
  obtain ⟨eq,hr⟩ := layer_compatibility hx h
  let z (i : ι) : Set.range X := ⟨X i,Set.mem_range_self i⟩
  let f (w : Set.range X) : ι := w.2.choose
  have xf (w : Set.range X) : X (f w) = w.val := w.2.choose_spec
  have ex (i) : X (f (z i)) = X i := xf (z i)
  have ey (i) : Y (f (z i)) = Y i := eq _ _ (ex i)
  have hin : Function.Injective (X ∘ f) := by
    intro i m e
    exact Subtype.ext ((xf i).symm.trans (e.trans (xf m)))
  have hx' (w) := hx (f w)
  have hy' (w) := hy (f w)
  have hr' (w) : InsideRow (X ∘ f) (z j) w → InsideRow (Y ∘ f) (z j) w := by
    simp only [InsideRow,Function.comp_apply,ex,ey]
    exact hr _
  obtain ⟨t,ht,p⟩ := layer_preparation (X := X ∘ f) hx' hin (z j)
  refine ⟨t,ht,?_⟩
  intro V τ l k a u hv he hτ hl hk g ha hu hz
  have ev (i) : V (f (z i)) = V i := plain_identical hy hv hk g (ey i)
  have hve : (V ∘ f) (z j) = (Y ∘ f) (z j) := (ev j).trans (he.trans (ey j).symm)
  have g' : plainBlocks (Y ∘ f) (V ∘ f) l k := by
    obtain ⟨G,hG⟩ := g
    exact ⟨G,fun w => hG (f w)⟩
  obtain ⟨δ,hδ,d⟩ := branch_transfer (X := X ∘ f) (Y := Y ∘ f) (V := V ∘ f)
    hx' hy' (fun w => hv (f w)) (z j) hr' hve hτ hl hk p g' ha hu hz
  refine ⟨δ,hδ,?_⟩
  rintro Z hs hj hd ⟨n,m,hn,hm,q⟩
  have ez (i) : Z (f (z i)) = Z i := plain_identical hx hs hm q (ex i)
  have hj' : (Z ∘ f) (z j) = (Y ∘ f) (z j) := (ez j).trans (hj.trans (ey j).symm)
  obtain ⟨G,hG⟩ := q
  obtain ⟨F,hF⟩ := d (Z ∘ f) (fun w => hs (f w)) hj' (fun w => hd (f w))
    ⟨n,m,hn,hm,G,fun w => hG (f w)⟩
  refine ⟨F,fun i => ?_⟩
  simpa only [Function.comp_apply,ez,ex,ey,ev,rowLine,layerRow,InsideRow,he] using hF (z i)

end QuantumCommon
