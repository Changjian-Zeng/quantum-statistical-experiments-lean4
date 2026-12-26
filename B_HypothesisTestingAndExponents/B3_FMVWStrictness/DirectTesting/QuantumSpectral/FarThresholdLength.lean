import QuantumSpectral.LengthReader

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A B P : Space m} {T : Set (Space m)}

/-- Every binary effect is bounded by the trace readout of the positive part. -/
theorem length_effect_bound (ha : A ∈ flatStates m) (hb : B ∈ flatStates m)
    (hp : 0 ≤ P) (hu : P ≤ 1) :
    (P * (A-B)).trace.re ≤ traceLength A B / 2 := by
  let h := ha.1.isHermitian.sub hb.1.isHermitian
  let U : Space m := h.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  let e := h.eigenvalues
  let d (i : Fin m) := (|e i| + e i) / 2
  let D (v : Fin m → ℝ) : Space m := diagonal (fun i => (v i : ℂ))
  let F (v : Fin m → ℝ) := U * D v * Uᴴ
  have tr (v : Fin m → ℝ) : (F v).trace.re = ∑ i, v i := by
    unfold F D
    rw [trace_mul_comm,← Matrix.mul_assoc,hl,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp
  have he : A - B = F e := h.spectral_theorem
  have tz : (∑ i, e i) = 0 := by
    rw [← tr,← he,trace_sub,ha.2,hb.2,sub_self,Complex.zero_re]
  have pd : (F d).PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    apply Complex.real_le_real.mpr
    unfold d
    linarith [neg_le_abs (e i)]
  have le : A-B ≤ F d := by
    rw [he,Matrix.le_iff]
    unfold F D
    rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    apply Complex.real_le_real.mpr
    unfold d
    linarith [le_abs_self (e i)]
  have k := trace_mono (Matrix.nonneg_iff_posSemidef.mp hp) le
  have l := trace_pair (Matrix.le_iff.mp hu) pd
  rw [Matrix.sub_mul, Matrix.one_mul,trace_sub,Complex.sub_re] at l
  refine k.trans ((sub_nonneg.mp l).trans_eq ?_)
  rw [tr,traceLength,dite_eq_left h]
  change (∑ i, (|e i| + e i) / 2) = (∑ i, |e i|) / 2
  rw [← Finset.sum_div,Finset.sum_add_distrib,tz,add_zero]

theorem length_lower (ha : A ∈ flatStates m) (ht : StateFamily T) :
    LowerSemicontinuousOn (traceLength A) T := by
  intro B hb a hab
  obtain ⟨P,hp,hu,_,e⟩ := traceLength_reader ha (ht.2 B hb)
  have hc : Continuous (fun Y : Space m => (P * (A-Y)).trace.re) := by
    have tr : Continuous (fun Z : Space m => Z.trace) := by fun_prop
    exact Complex.continuous_re.comp (tr.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have h : a/2 < (P * (A-B)).trace.re := by rw [e]; linarith
  have hb' := (hc.continuousWithinAt (x := B) (s := T)).eventually (lt_mem_nhds h)
  filter_upwards [hb',self_mem_nhdsWithin] with C hit hC
  have k := hit.trans_le (length_effect_bound ha (ht.2 C hC) hp hu)
  linarith

theorem length_attained (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) :
    ∃ B ∈ T, ∀ C ∈ T, traceLength A B ≤ traceLength A C := by
  obtain ⟨B,hb,least⟩ := LowerSemicontinuousOn.exists_isMinOn ht.1 ct (length_lower ha ht)
  exact ⟨B,hb,fun _ hc => least hc⟩

end QuantumSpectral

#print axioms QuantumSpectral.length_effect_bound
#print axioms QuantumSpectral.length_lower
#print axioms QuantumSpectral.length_attained
