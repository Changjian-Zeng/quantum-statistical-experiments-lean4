import QuantumCommon.ParallelUpper
import QuantumCommon.BinaryPTP

/-! Data processing for common substates under positive maps and for the
parallel sum under completely positive maps. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [Fintype J] {A B : Sq I} {C D : Sq J}

theorem trace_set_mono (h : PositiveExact (binaryRows A B) (binaryRows C D)) :
    commonTraces A B ⊆ commonTraces C D := by
  obtain ⟨Φ, hΦ⟩ := h
  have ha : Φ.act A = C := hΦ 0
  have hb : Φ.act B = D := hΦ 1
  rintro s ⟨Z,hz,hu,hv,rfl⟩
  refine ⟨Φ.act Z, Φ.positive _ hz, ?_, ?_, by rw [Φ.trace_eq]⟩
  · rw [← ha, ← map_sub]
    exact Φ.positive _ hu
  · rw [← hb, ← map_sub]
    exact Φ.positive _ hv

theorem common_sup_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : PositiveExact (binaryRows A B) (binaryRows C D)) :
    sSup (commonTraces A B) ≤ sSup (commonTraces C D) := by
  have hz : (0:ℝ) ∈ commonTraces A B :=
    ⟨0, PosSemidef.zero, by rwa [sub_zero], by rwa [sub_zero], by simp⟩
  refine csSup_le_csSup ⟨C.trace.re, ?_⟩ ⟨_,hz⟩ (trace_set_mono h)
  rintro _ ⟨Z,_,h₀,_,rfl⟩
  have hw := (Complex.nonneg_iff.mp h₀.trace_nonneg).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at hw

variable [DecidableEq I] [DecidableEq J]

theorem parallel_positive_transport (ha : A.PosDef) (hb : B.PosDef)
    (hc : C.PosDef) (hd : D.PosDef)
    (h : PositiveExact (binaryRows A B) (binaryRows C D)) :
    ((A⁻¹+B⁻¹)⁻¹).trace.re ≤ 2 * ((C⁻¹+D⁻¹)⁻¹).trace.re :=
  (common_trace_sandwich ha hb).1.trans
    ((common_sup_mono ha.posSemidef hb.posSemidef h).trans
      (common_trace_sandwich hc hd).2)

private theorem optimal_split (ha : A.PosDef) (hb : B.PosDef) :
    let L := (A⁻¹+B⁻¹)⁻¹
    ∃ X Y : Sq I, X + Y = 1 ∧ X*A = L ∧ Y*B = L ∧ X*A*Xᴴ + Y*B*Yᴴ = L := by
  let L := (A⁻¹+B⁻¹)⁻¹
  have hw : (A⁻¹+B⁻¹).PosDef := ha.inv.add hb.inv
  have hu : L*A⁻¹ + L*B⁻¹ = 1 := by
    rw [← Matrix.mul_add]
    exact Matrix.nonsing_inv_mul _ ((A⁻¹+B⁻¹).isUnit_iff_isUnit_det.mp hw.isUnit)
  have h₁ : L*A⁻¹*A = L := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp ha.isUnit),
      Matrix.mul_one]
  have h₂ : L*B⁻¹*B = L := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hb.isUnit),
      Matrix.mul_one]
  refine ⟨L*A⁻¹, L*B⁻¹, hu, h₁, h₂, ?_⟩
  rw [h₁, h₂, ← Matrix.mul_add, ← conjTranspose_add, hu, conjTranspose_one, Matrix.mul_one]

omit [DecidableEq J] [Fintype J] in
/-- Every rectangular split of K gives an upper bound for the parallel
sum compressed by K. -/
theorem parallel_split_bound (ha : A.PosDef) (hb : B.PosDef)
    (F G K : Matrix J I ℂ) (hk : F+G = K) :
    (F*A*Fᴴ + G*B*Gᴴ - K*(A⁻¹+B⁻¹)⁻¹*Kᴴ).PosSemidef := by
  obtain ⟨X,Y,hu,h₁,h₂,_⟩ := optimal_split ha hb
  let L := (A⁻¹+B⁻¹)⁻¹
  let U := F - K*X
  have hv : U = K*Y - G := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [hk, ← Matrix.mul_add, add_comm Y, hu, Matrix.mul_one]
  have hf : F*A = U*A + K*L := by
    unfold U
    rw [Matrix.sub_mul, Matrix.mul_assoc K X, h₁, sub_add_cancel]
  have hg : G*B = K*L - U*B := by
    rw [hv, Matrix.sub_mul, Matrix.mul_assoc K Y, h₂, sub_sub_cancel]
  have hdiff : A*Fᴴ - B*Gᴴ = (A+B)*Uᴴ := by
    have h₀ : F*A - G*B = U*(A+B) := by
      rw [hf, hg, Matrix.mul_add]
      abel
    simpa only [conjTranspose_sub, conjTranspose_mul, conjTranspose_add, ha.1.eq, hb.1.eq]
      using congrArg Matrix.conjTranspose h₀
  have he : F*A*Fᴴ + G*B*Gᴴ - K*L*Kᴴ = U*(A+B)*Uᴴ := by
    calc
      _ = U*(A*Fᴴ-B*Gᴴ) + K*L*(F+G)ᴴ - K*L*Kᴴ := by
        rw [hf, hg, Matrix.add_mul, Matrix.sub_mul (K*L) (U*B) Gᴴ, Matrix.mul_sub, conjTranspose_add,
          Matrix.mul_add, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U]
        abel
      _ = U*(A+B)*Uᴴ := by rw [hdiff, hk, add_sub_cancel_right, Matrix.mul_assoc]
  rw [he]
  exact (ha.posSemidef.add hb.posSemidef).mul_mul_conjTranspose_same U

theorem parallel_cp (Φ : CPMap I J) (ha : A.PosDef) (hb : B.PosDef)
    (hc : (Φ.apply A).PosDef) (hd : (Φ.apply B).PosDef) :
    (( (Φ.apply A)⁻¹ + (Φ.apply B)⁻¹ )⁻¹ - Φ.apply ((A⁻¹+B⁻¹)⁻¹)).PosSemidef := by
  obtain ⟨X,Y,hu,_,_,he⟩ := optimal_split hc hd
  rw [← he]
  simp only [CPMap.apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum _ (fun r _ => ?_)
  have h := parallel_split_bound ha hb (X*Φ.kraus r) (Y*Φ.kraus r) (Φ.kraus r)
    (by rw [← Matrix.add_mul, hu, Matrix.one_mul])
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using h

theorem parallel_cptp (Φ : CPTPMap I J) (ha : A.PosDef) (hb : B.PosDef)
    (hc : (Φ.apply A).PosDef) (hd : (Φ.apply B).PosDef) :
    (((Φ.apply A)⁻¹ + (Φ.apply B)⁻¹)⁻¹ - Φ.apply ((A⁻¹+B⁻¹)⁻¹)).PosSemidef :=
  parallel_cp Φ.toCPMap ha hb hc hd

theorem parallel_cptp_trace (Φ : CPTPMap I J) (ha : A.PosDef) (hb : B.PosDef)
    (hc : (Φ.apply A).PosDef) (hd : (Φ.apply B).PosDef) :
    ((A⁻¹+B⁻¹)⁻¹).trace.re ≤ (((Φ.apply A)⁻¹+(Φ.apply B)⁻¹)⁻¹).trace.re := by
  have h := (Complex.nonneg_iff.mp (parallel_cptp Φ ha hb hc hd).trace_nonneg).1
  rwa [trace_sub, Φ.apply_trace, Complex.sub_re, sub_nonneg] at h

end QuantumCommon
