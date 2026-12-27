import LayerCenter
import FlagPreparation
import SupportLetter

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 1200000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {j : ι} {t : ℕ}

def InsideRow (X : ι → Sq I) (j i : ι) : Prop :=
  LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin

def layerRow (X : ι → Sq I) (j : ι) (U V : Sq J) (i : ι) : Sq J :=
  if InsideRow X j i then U else V

def NearCenter (X : ι → Sq I) (j : ι) (U : Sq J) (T : ι → Sq J) : Prop :=
  ∀ i, (T i).IsHermitian ∧ (T i).trace = 1 ∧
    (InsideRow X j i → LinearMap.range (T i).mulVecLin ≤ LinearMap.range U.mulVecLin)

/-- Fix the number of source copies before choosing the output space or the two centers. -/
def LayerPreparation (X : ι → Sq I) (j : ι) (t : ℕ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (U V : Sq D),
    IsQuantumState U → IsFaithfulState ((2:ℝ) • V - U) →
    ∀ {α : Type} {l : Filter α} (T : α → ι → Sq D),
    (∀ᶠ x in l, NearCenter X j U (T x)) →
    (∀ i, Tendsto (fun x => T x i) l (𝓝 (layerRow X j U V i))) →
      ∀ᶠ x in l, Exact (fun i => tensorPowerMat (X i) t) (T x)

theorem layer_preparation [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hi : Function.Injective X) (j : ι) : ∃ t, 0 < t ∧ LayerPreparation X j t := by
  classical
  obtain ⟨t,ht,p⟩ := flag_preparation hx hi j
  refine ⟨t,ht,?_⟩
  intro D _ _ _ U V hu hv α l T hz hc
  let A (x : α) (i : ι) := if InsideRow X j i then T x i else U
  let B (x : α) (i : ι) := if InsideRow X j i then (2:ℝ) • V - U else (2:ℝ) • T x i - U
  have a : ∀ᶠ x in l, Exact noisyLetter (A x) := by
    apply support_letter_neighborhood hu
    · filter_upwards [hz] with x hx' i
      unfold A
      split
      · exact ⟨(hx' i).1,(hx' i).2.1,(hx' i).2.2 ‹_›⟩
      · exact ⟨hu.1.isHermitian,hu.2,le_rfl⟩
    · intro i
      by_cases h : InsideRow X j i
      · simpa only [A,layerRow,h,ite_true] using hc i
      · simp only [A,h,ite_false]
        exact tendsto_const_nhds
  have b : ∀ᶠ x in l, Exact noisyLetter (B x) := by
    apply letter_neighborhood hv.1
    · filter_upwards [hz] with x hx' i
      unfold B
      split
      · exact ⟨hv.1.isHermitian,hv.2⟩
      · refine ⟨((hx' i).1.smul (by simp [IsSelfAdjoint])).sub hu.1.isHermitian,?_⟩
        rw [trace_sub,trace_smul,(hx' i).2.1,hu.2,Complex.real_smul]
        norm_num
    · intro i
      by_cases h : InsideRow X j i
      · simp only [B,h,ite_true]
        exact tendsto_const_nhds
      · simpa only [B,layerRow,h,ite_false] using
          (((hc i).const_smul (2:ℝ)).sub (tendsto_const_nhds (x := U)))
  filter_upwards [a,b] with x ha hb
  have v := p (A x) (B x) ha hb
  convert v using 1
  funext i
  unfold A B InsideRow
  split
  · rfl
  module

variable {σ τ : Sq J}

omit [DecidableEq J] [DecidableEq I] [Fintype J] in
theorem layer_row_power (X : ι → Sq I) (j : ι) (U V : Sq J) (n : ℕ) (i : ι) :
    tensorPowerMat (layerRow X j U V i) n =
    layerRow X j (tensorPowerMat U n) (tensorPowerMat V n) i := by
  unfold layerRow
  split <;> rfl

theorem layer_power_near [Nonempty J] {α : Type} {l : Filter α} (hp : LayerPreparation X j t)
    (hs : IsQuantumState σ) (ht : IsFaithfulState τ) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) (hsz : (n:ℝ) * u ≤ 1/2) (T : α → ι → Sq (Fin n → J))
    (hz : ∀ᶠ x in l, NearCenter X j (tensorPowerMat σ n) (T x))
    (hc : ∀ i, Tendsto (fun x => T x i) l
      (𝓝 (tensorPowerMat (layerRow X j σ (outerLetter σ τ u) i) n))) :
    ∀ᶠ x in l, Exact (fun i => tensorPowerMat (X i) t) (T x) := by
  have h := tensorPowerMat_isQuantumState hs n
  apply hp _ (tensorPowerMat (outerLetter σ τ u) n) h _ T hz
  · simpa only [layer_row_power] using hc
  refine ⟨flag_center_positive hs ht hu hn hsz,?_⟩
  rw [trace_sub,trace_smul,h.2,
    (tensorPowerMat_isQuantumState (outer_state hs ht hu).isQuantumState n).2,Complex.real_smul]
  norm_num

end QuantumCommon
