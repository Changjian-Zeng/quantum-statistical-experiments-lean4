import QuantumCommon.MaskGain
import QuantumCommon.MaskChannel
import QuantumCommon.SingularPairWeigh

/-! If both shorted endpoints strictly exceed the single-copy optimum,
two copies improve strictly on its square. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {A B Z : Sq I}

theorem mask_short_residual (ha : A.PosSemidef) (hb : B.PosSemidef) (hz : Z.PosSemidef)
    (haz : (A-Z).PosSemidef) (hbz : (B-Z).PosSemidef)
    (ht : Z.trace.re < commonProfile A B 0) :
    ∃ (X : Sq I) (v : ℝ), X.PosSemidef ∧ X ≠ 0 ∧ (A-Z-X).PosSemidef ∧ 0 < v ∧
      (B-(v:ℂ) • X).PosSemidef ∧ X.trace.re = commonProfile A B 0 - Z.trace.re := by
  obtain ⟨W,_,hA,_,⟨t,hB⟩,hT,hm⟩ := profile_zero_short ha hb
  have hr := range_le_of_scaled_bound hz hb (t := 0) (by simpa using hbz)
  have hX := hm Z hz haz hr
  have htr : (W-Z).trace.re = commonProfile A B 0 - Z.trace.re := by
    rw [trace_sub,Complex.sub_re,hT]
  refine ⟨W-Z,Real.exp (-t),hX,?_,?_,Real.exp_pos _,?_,htr⟩
  · intro e
    rw [e,trace_zero,Complex.zero_re] at htr
    exact (sub_pos.mpr ht).ne htr
  · rwa [sub_sub_sub_cancel_right]
  · have hres : (tiltRow B t - (W-Z)).PosSemidef := by
      rw [sub_sub_eq_add_sub,add_sub_right_comm]
      exact hB.add hz
    have he := hres.smul (show (0:ℂ) ≤ (Real.exp (-t) : ℂ) by exact_mod_cast (Real.exp_pos _).le)
    rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one,one_smul] at he

theorem mask_double_gain (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hl : sSup (commonTraces A B) < commonProfile A B 0)
    (hr : sSup (commonTraces B A) < commonProfile B A 0) :
    ∃ w ∈ commonTraces (A ⊗ₖ A) (B ⊗ₖ B), sSup (commonTraces A B)^2 < w := by
  obtain ⟨Z,hz,haz,hbz,ht⟩ := (common_trace_max ha hb).1
  have he : Z.trace.re ≤ sSup (commonTraces B A) :=
    (common_trace_max hb ha).2 ⟨Z,hz,hbz,haz,rfl⟩
  obtain ⟨X,v,hx,hnx,hax,hv,hbx,_⟩ := mask_short_residual ha hb hz haz hbz (ht.symm.trans_lt hl)
  obtain ⟨Y,u,hy,hny,hby,hu,hay,_⟩ := mask_short_residual hb ha hz hbz haz (he.trans_lt hr)
  obtain ⟨_,hw,hA,hB,_,hg⟩ := mask_gain_tensor ha hb hz hx hy hnx hny hax hby hu hv hay hbx
  rw [ht]
  exact ⟨_,⟨_,hw,hA,hB,rfl⟩,hg⟩

theorem mask_root_or_endpoint (ha : A.PosSemidef) (hb : B.PosSemidef)
    (he : commonRoot A B ≤ sSup (commonTraces A B)) :
    commonProfile A B 0 ≤ sSup (commonTraces A B) ∨
    commonProfile B A 0 ≤ sSup (commonTraces B A) := by
  by_contra! h
  obtain ⟨w,hw,hg⟩ := mask_double_gain ha hb h.1 h.2
  have hle := trace_le_root (ha.kronecker ha) (hb.kronecker hb) hw
  obtain ⟨s,hs,hs'⟩ := (profile_min ha hb).1
  rw [(root_tensor_exact ha hb ha hb).2.mpr ⟨s,hs,hs',hs'⟩,← sq] at hle
  exact hg.not_ge (hle.trans (pow_le_pow_left₀ (psd_root_nn ha hb) he 2))

end QuantumCommon