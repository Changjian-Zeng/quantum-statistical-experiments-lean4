import PinDiffSum

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

theorem diff_upper (ht : T.PosSemidef) : T ≤ T.trace.re • (1:Sq I) := by
  simpa only [Complex.coe_smul] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one ht)

theorem diff_small (ht : T.PosSemidef) :
    ∀ᶠ c : ℝ in atTop, c⁻¹ • T ≤ (1:Sq I) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop T.trace.re] with c hc h
  have p := smul_le_smul_of_nonneg_left ((diff_upper ht).trans (diff_id_le h))
    (inv_pos.mpr hc).le
  rwa [inv_smul_smul₀ hc.ne'] at p

variable {D : Type} [Fintype D] {S : E → Sq I} {U : D → Sq I}

def diffMix (S : E → Sq I) (U : D → Sq I) (a b : ℝ) : E ⊕ D → Sq I :=
  Sum.elim (fun j => √a • S j) (fun j => √b • U j)

theorem diffMix_apply (S : E → Sq I) (U : D → Sq I) (ha : 0 ≤ a) (hb : 0 ≤ b) (T : Sq I) :
    diffApply (diffMix S U a b) T = a • diffApply S T + b • diffApply U T := by
  simp only [diffApply,Fintype.sum_sum_type,diffMix,Sum.elim_inl,Sum.elim_inr,
    Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt ha,Real.mul_self_sqrt hb,Finset.smul_sum]

theorem diffMix_adj (S : E → Sq I) (U : D → Sq I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    diffAdj (diffMix S U a b) 1 = a • diffAdj S 1 + b • diffAdj U 1 := by
  simp only [diffAdj,Fintype.sum_sum_type,diffMix,Sum.elim_inl,Sum.elim_inr,
    Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt ha,Real.mul_self_sqrt hb,Finset.smul_sum]

theorem diffMix_inter {V : E → Sq I} {W : D → Sq I}
    (l : ∀ j, V j * T = T * S j) (r : ∀ j, W j * T = T * U j) :
    ∀ j, diffMix V W a b j * T = T * diffMix S U a b j := by
  rintro (i|i) <;> simp only [diffMix,Sum.elim_inl,Sum.elim_inr,Matrix.smul_mul,
    Matrix.mul_smul,l,r]

theorem diff_replacement (hs : IsQuantumState T) (ha : IsQuantumState H) :
    ∃ (E : Type) (_ : Fintype E) (K : E → Sq I), diffAdj K 1 = 1 ∧ diffApply K T = H := by
  let P := relabel (Equiv.refl Unit) (Equiv.punitProd I).symm (mixedPrep Unit ha)
  let Q := relabel (Equiv.punitProd I).symm (Equiv.refl Unit) (partialChannel Unit I)
  have p : P.apply 1 = H := by
    have g := relabel_apply (Equiv.refl Unit) (Equiv.punitProd I).symm (mixedPrep Unit ha) 1
    rw [mixed_apply,pinned_cut] at g
    exact g
  have q : Q.apply T = 1 := by
    have g := Q.apply_trace T
    rw [hs.2] at g
    ext ⟨⟩ ⟨⟩ : 1
    simpa [Matrix.trace] using g
  let Φ := P.comp Q
  refine ⟨Fin Φ.krausLen,inferInstance,Φ.kraus,?_,?_⟩
  · simpa only [diffAdj,Matrix.mul_one] using Φ.trace_preserving
  · change (P.comp Q).apply T = H
    rw [CPTPMap.comp_apply,q,p]

theorem diff_finite [Finite L] (U : D → Sq I) (X : L → Sq I) (hx : ∀ i, (X i).PosDef)
    (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ b ≤ r ∧ ∀ i, ∃ W : D → Sq I,
      (∀ j, W j * X i = X i * U j) ∧ b • diffApply W 1 ≤ (1:Sq I) ∧
      b • diffAdj W 1 ≤ (1:Sq I) := by
  let W := fun i j => X i * U j * (X i)⁻¹
  have f (i : L) := (diff_small (diffApply_pos (W i) Matrix.PosSemidef.one)).and
    (diff_small (diffAdj_pos (W i) Matrix.PosSemidef.one))
  obtain ⟨c,hc,h⟩ := ((eventually_ge_atTop r⁻¹).and (eventually_all.mpr f)).exists
  have cp := lt_of_lt_of_le (inv_pos.mpr hr) hc
  have cr : c⁻¹ ≤ r := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hr) hc
  refine ⟨c⁻¹,inv_pos.mpr cp,cr,fun i => ⟨W i,?_,h i⟩⟩
  intro j
  simp only [W,Matrix.mul_assoc _ (X i)⁻¹ (X i),Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hx i).isUnit),Matrix.mul_one]

end PinnedRates
#print axioms PinnedRates.diff_upper
#print axioms PinnedRates.diff_small
#print axioms PinnedRates.diffMix
#print axioms PinnedRates.diffMix_apply
#print axioms PinnedRates.diffMix_adj
#print axioms PinnedRates.diffMix_inter
#print axioms PinnedRates.diff_replacement
#print axioms PinnedRates.diff_finite