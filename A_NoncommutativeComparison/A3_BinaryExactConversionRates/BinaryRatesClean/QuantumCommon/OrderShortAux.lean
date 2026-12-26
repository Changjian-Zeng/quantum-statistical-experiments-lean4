import QuantumCommon.OrderShort
import QuantumCommon.CalibBound

/-! Shorting only the auxiliary factor on a product support. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Sq I} {K U S : Sq J} {Z : Sq (I × J)}

theorem short_identity (ha : A.PosSemidef) :
    (∃ t, (tiltRow (1 : Sq I) t - A).PosSemidef) ∧
    A.trace.re = commonProfile A 1 0 := by
  have h₁ : (1 : Sq I).PosSemidef := PosSemidef.one
  have h := psd_le_trace_re_smul_one ha
  have hp := (Complex.nonneg_iff.mp ha.trace_nonneg).1
  have ht : (tiltRow (1 : Sq I) (Real.log (1+A.trace.re)) - A).PosSemidef := by
    rw [tiltRow,Real.exp_log (by positivity),Complex.ofReal_add,Complex.ofReal_one,
      add_smul,one_smul,add_sub_assoc]
    exact h₁.add h
  refine ⟨⟨_,ht⟩,le_antisymm ?_ ?_⟩
  · exact (profile_zero_scaled_traces ha h₁).2 ⟨_,A,ha,by rw [sub_self];exact PosSemidef.zero,ht,rfl⟩
  obtain ⟨_,g⟩ := (profile_zero_scaled_traces ha h₁).1
  exact subtrace_le g

theorem short_aux_bound (ha : A.PosSemidef) (hk : K.PosSemidef) (hu : U.PosSemidef)
    (hs : S.PosSemidef) (hKS : (K-S).PosSemidef)
    (hUS : ∃ t, (tiltRow U t-S).PosSemidef) (eS : S.trace.re = commonProfile K U 0)
    (hz : Z.PosSemidef) (hZ : (A ⊗ₖ K - Z).PosSemidef)
    (hU : ∃ t, (tiltRow ((1 : Sq I) ⊗ₖ U) t - Z).PosSemidef) :
    (A ⊗ₖ S - Z).PosSemidef := by
  have h₁ : (1 : Sq I).PosSemidef := PosSemidef.one
  obtain ⟨hA,eA⟩ := short_identity ha
  obtain ⟨h₁',h₂',h₃'⟩ := short_tensor ha h₁ hk hu ha
    (by rw [sub_self];exact PosSemidef.zero) hA eA hs hKS hUS eS
  exact short_dominates (ha.kronecker hk) (h₁.kronecker hu) (ha.kronecker hs)
    h₁' h₂' h₃' hz hZ hU

theorem short_aux_full (hl : K.PosSemidef) (hu : U.PosSemidef)
    (hsub : ∃ t, (tiltRow K t-U).PosSemidef)
    (hs : S.PosSemidef) (hLS : (K-S).PosSemidef)
    (hUS : ∃ t, (tiltRow U t-S).PosSemidef) (es : S.trace.re = commonProfile K U 0) :
    ∃ t, (tiltRow S t-U).PosSemidef := by
  obtain ⟨t,ht⟩ := hsub
  have ht' (r : ℝ) : (0:ℂ) ≤ (Real.exp r : ℂ) := by exact_mod_cast (Real.exp_pos r).le
  have hK : (K-tiltRow U (-t)).PosSemidef := by
    have e := ht.smul (ht' (-t))
    rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one,one_smul] at e
  have h := short_dominates hl hu hs hLS hUS es (tiltRow_psd hu (-t)) hK
    ⟨-t,by rw [sub_self];exact PosSemidef.zero⟩
  have e := h.smul (ht' t)
  refine ⟨t,?_⟩
  rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,Complex.ofReal_one,one_smul] at e

end QuantumCommon
