import JoinedLabels
import PairedDistance

noncomputable section
namespace PairedDelivery
open InnerProductSpace Module ContinuousLinearMap GroupSampling GramPreparation
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000

variable {I J D H E : Type} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open PairedDistance PairedTransfer

def Accurate (W Y : E →L[ℂ] E) (δ : ℝ) : Prop :=
  ∃ (hW : W.toLinearMap.IsSymmetric) (hY : Y.toLinearMap.IsSymmetric),
    PairedDistance.traceDist W Y hW hY ≤ δ

theorem retained_trace {u : I → H} {w : I → ℝ} {X : H →L[ℂ] H}
    (h : Orthonormal ℂ u) (le : mixture u w ≤ X)
    (tr : LinearMap.trace ℂ H X.toLinearMap = 1) :
    LinearMap.trace ℂ H (X - mixture u w).toLinearMap = ((1 - ∑ i, w i : ℝ) : ℂ) ∧
      ∑ i, w i ≤ 1 := by
  have trace : outputTrace (X - mixture u w) = ((1 - ∑ i, w i : ℝ) : ℂ) := by
    change outputTrace X = 1 at tr
    rw [map_sub, tr, Complex.ofReal_sub, Complex.ofReal_one, sub_right_inj]
    simp only [mixture, map_sum, map_smul, output_trace_one, h.norm_eq_one, one_pow,
      Complex.ofReal_one, smul_eq_mul, mul_one, Complex.ofReal_sum]
  refine ⟨trace, ?_⟩
  obtain ⟨v, hv⟩ := root_columns (sub_nonneg.mpr le)
  have m : ∑ i, ‖v i‖^2 = 1 - ∑ i, w i := by
    apply Complex.ofReal_injective
    rw [← output_trace_sum, hv, trace]
  apply sub_nonneg.mp
  rw [← m]
  exact Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖

theorem tail_control (K : D → H →L[ℂ] E) (tp : ∑ d, (adjoint (K d)).comp (K d) = 1)
    {X S : H →L[ℂ] H} {Y : E →L[ℂ] E} {t δ : ℝ}
    (hy : 0 ≤ Y) (ty : LinearMap.trace ℂ E Y.toLinearMap = 1)
    (hs : PairedTransfer.send K S = (t : ℂ) • Y)
    (hx : S ≤ X) (tx : LinearMap.trace ℂ H (X - S).toLinearMap = ((1-t : ℝ) : ℂ))
    (ht : t ≤ 1) (he : 1 - t ≤ δ) :
    Accurate (PairedTransfer.send K X) Y δ := by
  have pos := send_positive K (sub_nonneg.mpr hx)
  have mass := (send_trace K tp (X-S)).trans tx
  have h := paired_distance pos hy ty mass ht
  have out : PairedTransfer.send K X = (t : ℂ) • Y + PairedTransfer.send K (X-S) := by
    rw [← hs, ← map_add, add_sub_cancel]
  rw [out]
  exact ⟨sum_symmetric t pos hy, target_symmetric hy, h.trans he⟩

theorem joint_delivery {k : ℕ} {r δ : ℝ}
    {u : I → H} {v : J → H} {A : D → I → E} {B : D → J → E}
    {w : I → ℝ} {s : J → ℝ} {a : I → E} {b : J → E}
    {R : I → J → ℂ} {Y Z : E →L[ℂ] E} {X T : H →L[ℂ] H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : SideBound A r) (hb : SideBound B r)
    (width : ∀ d, imageWidth (A d) (B d) ≤ k)
    (unitA : ∀ i, ‖a i‖ = 1) (unitB : ∀ j, ‖b j‖ = 1)
    (cross : ∀ i j, ⟪u i,v j⟫_ℂ = (∑ d, ⟪A d i,B d j⟫_ℂ) + R i j * ⟪a i,b j⟫_ℂ)
    (rows : ∀ i, ∑ j, ‖R i j‖ ≤ 1-r) (cols : ∀ j, ∑ i, ‖R i j‖ ≤ 1-r)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ j, 0 ≤ s j)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (ty : LinearMap.trace ℂ E Y.toLinearMap = 1) (tz : LinearMap.trace ℂ E Z.toLinearMap = 1)
    (ly : columnOutput A w + extra a w (fun i => ∑ j, ‖R i j‖) ≤ ((∑ i, w i : ℝ) : ℂ) • Y)
    (lz : columnOutput B s + extra b s (fun j => ∑ i, ‖R i j‖) ≤ ((∑ j, s j : ℝ) : ℂ) • Z)
    (hx : mixture u w ≤ X) (ht : mixture v s ≤ T)
    (nx : LinearMap.trace ℂ H X.toLinearMap = 1) (nt : LinearMap.trace ℂ H T.toLinearMap = 1)
    (ew : 1-∑ i, w i ≤ δ) (es : 1-∑ j, s j ≤ δ) :
    ∃ K : Indices (D ⊕ (I × J)) I J H E → H →L[ℂ] E,
      (∀ z, finrank ℂ (LinearMap.range (K z).toLinearMap) ≤ max 2 k) ∧
      (∑ z, (adjoint (K z)).comp (K z) = 1) ∧
      PairedTransfer.send K (mixture u w) = ((∑ i, w i : ℝ) : ℂ) • Y ∧
      PairedTransfer.send K (mixture v s) = ((∑ j, s j : ℝ) : ℂ) • Z ∧
      Accurate (PairedTransfer.send K X) Y δ ∧ Accurate (PairedTransfer.send K T) Z δ := by
  obtain ⟨tx,tw⟩ := retained_trace hu hx nx
  obtain ⟨tt,ts⟩ := retained_trace hv ht nt
  obtain ⟨P,Q,_,_,_,c,small,p,q,lp,lq⟩ :=
    FarCells.far_cells (X := fun i j => R i j * ⟪a i,b j⟫_ℂ)
      unitA unitB (fun _ _ => rfl) rows cols
  have eq (i : I) (j : J) :
      ∑ d, ⟪Sum.elim A P d i, Sum.elim B Q d j⟫_ℂ = ⟪u i,v j⟫_ℂ := by
    rw [Fintype.sum_sum_type, cross]
    exact congrArg ((∑ d, ⟪A d i,B d j⟫_ℂ) + ·) (c i j)
  obtain ⟨K,rk,tp,_,el,er⟩ := paired_transfer hu hv (add_side ha p) (add_side hb q) eq
    (add_width width small) hw hs hy hz ty tz (added_le lp ly) (added_le lq lz)
  refine ⟨K, fun z => (rk z).trans ?_, tp, el, er,
    tail_control K tp hy ty el hx tx tw ew, tail_control K tp hz tz er ht tt ts es⟩
  omega

end PairedDelivery
