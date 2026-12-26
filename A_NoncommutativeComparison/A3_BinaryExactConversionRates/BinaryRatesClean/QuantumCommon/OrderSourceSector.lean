import QuantumCommon.OrderSourceSectorPeak

/-! A maximal overlap sector for a nonorthogonal pair. We compress both
spectral inequalities onto the second support, keeping the exact eigenvalue
equation in addition to the repaired positive gap. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] [DecidableEq I] {K L E F U : Sq I}

omit [DecidableEq I] in
private theorem sector_adj (he : E.PosSemidef) (hk : K.PosSemidef) (h : E*K=K) :
    K*E=K := by
  simpa only [Matrix.conjTranspose_mul,he.1.eq,hk.1.eq] using
    congrArg Matrix.conjTranspose h

omit [DecidableEq I] in
private theorem sector_nonzero (hk : K.PosSemidef) (he : E.PosSemidef)
    (hf : F.PosSemidef) (hee : E*E=E) (hek : E*K=K) (hfl : F*L=L)
    (hne : K*L ≠ 0) : F*E*F ≠ 0 := by
  intro hz
  have hef : E*F = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul,he.1.eq,hf.1.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc F E E, hee,hz]
  have hke := sector_adj he hk hek
  apply hne
  calc
    K*L = (K*E)*(F*L) := by rw [hke,hfl]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc K E F,hef,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq I] in
private theorem sector_proj_le (hf : F.PosSemidef) (hu : U.PosSemidef)
    (hff : F*F=F) (huu : U*U=U) (hfu : F*U=U) : (F-U).PosSemidef := by
  have huf := sector_adj hf hu hfu
  have h := Matrix.posSemidef_conjTranspose_mul_self (F-U)
  rwa [conjTranspose_sub,hf.1.eq,hu.1.eq,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,hff,hfu,huf,huu,sub_self,sub_zero] at h

theorem source_sector (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K * L ≠ 0) :
    ∃ (E F U : Sq I) (c δ t s u : ℝ),
      E.PosSemidef ∧ E*E=E ∧ F.PosSemidef ∧ F*F=F ∧ U.PosSemidef ∧ U*U=U ∧
      U ≠ 0 ∧ 0 < c ∧ 0 < δ ∧ E*K=K ∧ F*L=L ∧ (tiltRow K t-E).PosSemidef ∧
      (tiltRow F s-L).PosSemidef ∧ (tiltRow L u-U).PosSemidef ∧ F*U=U ∧
      F*E*F*U=(c:ℂ)•U ∧ ((c:ℂ)•F - F*E*F).PosSemidef ∧
      (((c:ℂ)•F - F*E*F)+U-(δ:ℂ)•F).PosSemidef := by
  obtain ⟨E,t,_,he,hee,hek,hke,_⟩ := sector_support hk
  obtain ⟨F,u,s,hf,hff,hfl,hlf,hfl'⟩ := sector_support hl
  let W := F*E*F
  have hw : W.PosSemidef := by
    simpa only [hf.1.eq] using he.mul_mul_conjTranspose_same F
  have hne' : W ≠ 0 := sector_nonzero hk he hf hee hek hfl hne
  have hfw : F*W=W := by unfold W; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hff]
  have hwf := sector_adj hf hw hfw
  obtain ⟨U,c,δ,hu,huu,hun,hc,hd,hwu,hwc,hwg⟩ := sector_peak hw hne'
  have hfu : F*U=U := by
    apply smul_right_injective _ (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')
    change (c:ℂ) • (F*U) = (c:ℂ) • U
    rw [← Matrix.mul_smul,← hwu,← Matrix.mul_assoc,hfw]
  have huf := sector_adj hf hu hfu
  refine ⟨E,F,U,c,δ,t,s,u,he,hee,hf,hff,hu,huu,hun,hc,hd,hek,hfl,hke,hfl',?_,
    hfu,hwu,?_,?_⟩
  · have hs := hlf.add (sector_proj_le hf hu hff huu hfu)
    rwa [sub_add_sub_cancel] at hs
  · simpa only [hf.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one,hff,hfw,hwf] using hwc.mul_mul_conjTranspose_same F
  · simpa only [hf.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,hff,hfw,hwf,hfu,huf] using
      hwg.mul_mul_conjTranspose_same F

end QuantumCommon
