import QuantumCommon.MaskChannel
import QuantumCommon.SingularPairProfile

/-! A scaled common substate that reaches the left endpoint is forced
as an operator. Tensoring two such witnesses preserves attainment. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B W Z : Sq I} {K L : Sq J}

omit [DecidableEq I] in
theorem short_eq_of_order {X Y : Sq I} (h : (X-Y).PosSemidef)
    (e : X.trace.re = Y.trace.re) : X = Y := by
  apply sub_eq_zero.mp
  apply h.trace_eq_zero_iff.mp
  apply Complex.ext
  · rw [trace_sub,Complex.sub_re,e,sub_self,Complex.zero_re]
  · exact (Complex.nonneg_iff.mp h.trace_nonneg).2.symm

theorem short_dominates (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hw : W.PosSemidef) (hAW : (A-W).PosSemidef)
    (hBW : ∃ t : ℝ, (tiltRow B t-W).PosSemidef) (eW : W.trace.re = commonProfile A B 0)
    (hz : Z.PosSemidef) (hAZ : (A-Z).PosSemidef)
    (hBZ : ∃ t : ℝ, (tiltRow B t-Z).PosSemidef) : (W-Z).PosSemidef := by
  obtain ⟨T,_,_,_,_,eT,hT⟩ := profile_zero_short ha hb
  obtain ⟨s,hs⟩ := hBW
  obtain ⟨t,ht⟩ := hBZ
  have hTW := hT W hw hAW (range_le_of_scaled_bound hw hb (t:=s) hs)
  have hTZ := hT Z hz hAZ (range_le_of_scaled_bound hz hb (t:=t) ht)
  rwa [short_eq_of_order hTW (eT.trans eW.symm)] at hTZ

theorem short_unique {S : Sq I} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hAS : (A-S).PosSemidef)
    (hBS : ∃ t : ℝ, (tiltRow B t-S).PosSemidef) (eS : S.trace.re = commonProfile A B 0)
    (hz : Z.PosSemidef) (hAZ : (A-Z).PosSemidef)
    (hBZ : ∃ t : ℝ, (tiltRow B t-Z).PosSemidef) (eZ : Z.trace.re = commonProfile A B 0) :
    S = Z :=
  short_eq_of_order (short_dominates ha hb hs hAS hBS eS hz hAZ hBZ) (eS.trans eZ.symm)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem short_kron_le {S : Sq J} (ha : A.PosSemidef) (hs : S.PosSemidef)
    (hAW : (A-W).PosSemidef) (hKS : (K-S).PosSemidef) :
    (A ⊗ₖ K - W ⊗ₖ S).PosSemidef := by
  have e : A ⊗ₖ K - W ⊗ₖ S = A ⊗ₖ (K-S) + (A-W) ⊗ₖ S := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change A i u * K j v - W i u * S j v =
      A i u * (K j v - S j v) + (A i u - W i u) * S j v
    ring
  rw [e]
  exact (ha.kronecker hKS).add (hAW.kronecker hs)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem short_tilt_tensor (B : Sq I) (L : Sq J) (s t : ℝ) :
    tiltRow (B ⊗ₖ L) (s+t) = tiltRow B s ⊗ₖ tiltRow L t := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [tiltRow,Real.exp_add,Complex.ofReal_mul,Matrix.smul_apply,smul_eq_mul,
    kroneckerMap_apply]
  ring

theorem short_tensor {S : Sq J} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (hw : W.PosSemidef) (hAW : (A-W).PosSemidef)
    (hBW : ∃ t : ℝ, (tiltRow B t-W).PosSemidef) (eW : W.trace.re = commonProfile A B 0)
    (hs : S.PosSemidef) (hKS : (K-S).PosSemidef)
    (hLS : ∃ t : ℝ, (tiltRow L t-S).PosSemidef) (eS : S.trace.re = commonProfile K L 0) :
    (A ⊗ₖ K - W ⊗ₖ S).PosSemidef ∧
    (∃ t : ℝ, (tiltRow (B ⊗ₖ L) t - W ⊗ₖ S).PosSemidef) ∧
    (W ⊗ₖ S).trace.re = commonProfile (A ⊗ₖ K) (B ⊗ₖ L) 0 := by
  obtain ⟨s,hs'⟩ := hBW
  obtain ⟨t,ht'⟩ := hLS
  refine ⟨short_kron_le ha hs hAW hKS,⟨s+t,?_⟩,?_⟩
  · rw [short_tilt_tensor]
    exact short_kron_le (tiltRow_psd hb s) hs hs' ht'
  · have e : (W.trace.re : ℂ) = W.trace :=
      Complex.ext rfl (Complex.nonneg_iff.mp hw.trace_nonneg).2
    rw [trace_kronecker,← e,Complex.re_ofReal_mul,
      profile_tensor ha hb hk hl ⟨le_rfl,zero_le_one⟩,eW,eS]

end QuantumCommon
