import NestRatePhysical

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

open NestCompact NestOrder

variable {I : Type} [Fintype I] [DecidableEq I] {f : M → ℝ≥0∞}

omit [DecidableEq I] in
theorem binary_state {A B : Sq I} (ha : IsQuantumState A) (hb : IsQuantumState B) :
    ∀ i, IsQuantumState (binaryRows A B i) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb

def LowerRow (f : M → ℝ≥0∞) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X : Fin 2 → Sq I)
    (hx : ∀ i, IsQuantumState (X i)) (t : ℝ≥0∞), t < f (pack hx) →
      ∀ᶠ B in 𝓝 (X 0), ∀ hb : IsQuantumState B, t < f (pack (binary_state hb (hx 1)))

theorem limit_lower (hf : Gauge R f) : LowerRow (limitRead f) := by
  intro I _ _ X hx t ht
  obtain ⟨d,p⟩ := lt_iSup_iff.mp ht
  obtain ⟨U,u,o,b⟩ := mem_nhds_iff.mp (corrects_all (hx 0) (hx 1) _ d.property)
  filter_upwards [o.mem_nhds b] with B h
  intro hb
  obtain ⟨e,a,y⟩ := (((firstMix_limit B (X 1)).eventually (o.mem_nhds h)).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have r : R (smooth (pack (binary_state hb (hx 1))) ⟨e,y⟩) (smooth (pack hx) d) :=
    u a (firstMix_state hb (hx 1) y)
  exact (p.trans_le (hf.mono r)).trans_le (le_iSup
    (fun s => f (smooth (pack (binary_state hb (hx 1))) s)) ⟨e,y⟩)

theorem lower_le (l : LowerRow f) (x : M) : f x ≤ limitRead f x := by
  obtain ⟨a,rfl⟩ := place_surj x
  by_contra! h
  have v := l a.D a.val a.state _ h
  obtain ⟨d,p,q⟩ := (((firstMix_limit (a.val 0) (a.val 1)).eventually v).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  exact (p (firstMix_state (a.state 0) (a.state 1) q)).not_ge
    (le_iSup (fun s => f (smooth (place a) s)) ⟨d,q⟩)

theorem lower_greatest (hf : Gauge R f) :
    IsGreatest {g : M → ℝ≥0∞ | LowerRow g ∧ g ≤ f} (limitRead f) := by
  refine ⟨⟨limit_lower hf,fun x => iSup_le fun d => hf.mono (smooth_drop x d)⟩,?_⟩
  intro g h x
  exact (lower_le h.1 x).trans (iSup_mono fun d => h.2 (smooth x d))

end NestTensor
#print axioms NestTensor.binary_state
#print axioms NestTensor.LowerRow
#print axioms NestTensor.limit_lower
#print axioms NestTensor.lower_le
#print axioms NestTensor.lower_greatest
