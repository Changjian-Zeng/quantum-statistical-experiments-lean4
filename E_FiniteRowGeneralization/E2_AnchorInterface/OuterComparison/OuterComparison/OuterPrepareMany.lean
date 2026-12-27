import OuterComparison.OuterPrepare

/-! A finite measurement followed by state preparation, with the
remaining outcome assigned to the common anchor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I J τ G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype G] {X : τ → Sq I} {E : G → Sq I} {R : Sq J} {D : G → Sq J}

theorem outer_measure_prepare (he : ∀ a, (E a).PosSemidef) (hs : ∑ a, E a = 1)
    (hd : ∀ a, IsQuantumState (D a)) :
    ∃ T : CPTPMap I J, ∀ W : Sq I, W.PosSemidef →
      T.apply W = ∑ a, (W * E a).trace.re • D a := by
  choose V hV using fun a => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (he a).nonneg
  simp only [Matrix.star_eq_conjTranspose] at hV
  choose U hU using fun a => constant_state_channel I (D a) (hd a)
  let K := fun z : Σ a, Fin (U a).krausLen => (U z.1).kraus z.2 * V z.1
  let e := Fintype.equivFin (Σ a, Fin (U a).krausLen)
  have hk : ∑ j, (K (e.symm j))ᴴ * K (e.symm j) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, K, kraus_gram, ← hV, hs]
  refine ⟨⟨⟨_,fun j => K (e.symm j)⟩,hk⟩,fun W hw => ?_⟩
  change ∑ j, K (e.symm j) * W * (K (e.symm j))ᴴ = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, K, ← kraus_outputs, hU]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trace_mul_comm W, hV a, ← trace_mul_cycle (V a) W (V a)ᴴ,
    ← Complex.coe_smul, outer_real_trace (hw.mul_mul_conjTranspose_same (V a))]

theorem outer_measure_remainder (he : ∀ a, (E a).PosSemidef)
    (hs : (1 - ∑ a, E a).PosSemidef) (hr : IsQuantumState R)
    (hd : ∀ a, IsQuantumState (D a)) :
    ∃ T : CPTPMap I J, ∀ W : Sq I, IsQuantumState W →
      T.apply W = (1 - ∑ a, (W * E a).trace.re) • R + ∑ a, (W * E a).trace.re • D a := by
  let F (b : Option G) := b.elim (1 - ∑ a, E a) E
  let B (b : Option G) := b.elim R D
  have hf (b) : (F b).PosSemidef := by cases b with
    | none => exact hs
    | some a => exact he a
  have hu : ∑ b, F b = 1 := by
    simp only [Fintype.sum_option, F, Option.elim, sub_add_cancel]
  have hb (b) : IsQuantumState (B b) := by cases b with
    | none => exact hr
    | some a => exact hd a
  obtain ⟨T,hT⟩ := outer_measure_prepare hf hu hb
  refine ⟨T,fun W hw => ?_⟩
  simp only [hT W hw.1, Fintype.sum_option, F, B, Option.elim, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_sum, trace_sub, trace_sum, hw.2, Complex.sub_re,
    Complex.one_re, Complex.re_sum]

theorem outer_prepare_many [DecidableEq G] {g : τ → G} {p : τ → ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (he : ∀ a, (E a).PosSemidef)
    (hs : (1 - ∑ a, E a).PosSemidef) (hr : IsQuantumState R)
    (hd : ∀ a, (D a).PosSemidef) (ht : ∀ a, (D a).trace.re ≤ 1)
    (hm : ∀ i a, (X i * E a).trace.re = if a = g i then p i else 0) :
    Exact X (fun i => (1 - p i * (D (g i)).trace.re) • R + p i • D (g i)) := by
  obtain ⟨T,hT⟩ := outer_measure_remainder he hs hr (fun a => outer_complete hr (hd a) (ht a))
  refine ⟨T, fun i => ?_⟩
  simp only [hT _ (hx i), hm, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
  congr 2
  ring

end QuantumCommon
