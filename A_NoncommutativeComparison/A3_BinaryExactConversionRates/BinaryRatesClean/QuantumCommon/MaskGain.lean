import QuantumCommon.SingularPairProfile

/-! Extra common mass on two copies. One tensor slot pays for a
residual of the first state, and the other pays for a residual of the
second. No full-rank or normalization hypothesis is required. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {A B Z X Y : Sq I} {u v : ℝ}

omit [DecidableEq I] in
theorem mask_trace_pos (hx : X.PosSemidef) (hnx : X ≠ 0) : 0 < X.trace.re := by
  obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp hx.trace_nonneg
  exact lt_of_le_of_ne hn fun e => hnx (hx.trace_eq_zero_iff.mp (Complex.ext e.symm hi.symm))

omit [Fintype I] [DecidableEq I] in
private theorem smaller_weight {c : ℝ} (hy : Y.PosSemidef)
    (hay : (A-(u:ℂ) • Y).PosSemidef) (hc : c ≤ u) : (A-(c:ℂ) • Y).PosSemidef := by
  have hw := hy.smul (show (0:ℂ) ≤ ((u-c:ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr hc)
  rw [Complex.ofReal_sub,sub_smul] at hw
  have he : A - (c:ℂ) • Y = A - (u:ℂ) • Y + ((u:ℂ) • Y - (c:ℂ) • Y) := by abel
  rw [he]
  exact hay.add hw

omit [DecidableEq I] in
theorem mask_gain_tensor (ha : A.PosSemidef) (hb : B.PosSemidef) (hz : Z.PosSemidef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hnx : X ≠ 0) (hny : Y ≠ 0)
    (hax : (A-Z-X).PosSemidef) (hby : (B-Z-Y).PosSemidef)
    (hu : 0 < u) (hv : 0 < v)
    (hay : (A-(u:ℂ) • Y).PosSemidef) (hbx : (B-(v:ℂ) • X).PosSemidef) :
    let c := min u v
    let W := Z ⊗ₖ Z + (c:ℂ) • (Y ⊗ₖ X)
    0 < c ∧ W.PosSemidef ∧ (A ⊗ₖ A-W).PosSemidef ∧ (B ⊗ₖ B-W).PosSemidef ∧
      W.trace.re = Z.trace.re^2 + c * (Y.trace.re * X.trace.re) ∧
      Z.trace.re^2 < W.trace.re := by
  let c := min u v
  let W := Z ⊗ₖ Z + (c:ℂ) • (Y ⊗ₖ X)
  have hc : 0 < c := lt_min hu hv
  have hya := smaller_weight hy hay (min_le_left u v)
  have hxb := smaller_weight hx hbx (min_le_right u v)
  have haz : (A-Z).PosSemidef := by simpa only [sub_add_cancel] using hax.add hx
  have hbz : (B-Z).PosSemidef := by simpa only [sub_add_cancel] using hby.add hy
  have hp : W.PosSemidef := (hz.kronecker hz).add
    ((hy.kronecker hx).smul (show (0:ℂ) ≤ (c:ℂ) by exact_mod_cast hc.le))
  have hA : A ⊗ₖ A - W =
      (A-Z) ⊗ₖ Z + A ⊗ₖ (A-Z-X) + (A-(c:ℂ) • Y) ⊗ₖ X := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [W,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
    ring
  have hB : B ⊗ₖ B - W =
      Z ⊗ₖ (B-Z) + (B-Z-Y) ⊗ₖ B + Y ⊗ₖ (B-(c:ℂ) • X) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [W,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
    ring
  have ht : W.trace.re = Z.trace.re^2 + c * (Y.trace.re * X.trace.re) := by
    unfold W
    rw [trace_add,trace_kronecker,trace_smul,trace_kronecker,smul_eq_mul,
      Complex.add_re,Complex.re_ofReal_mul,Complex.mul_re,Complex.mul_re,
      (Complex.nonneg_iff.mp hz.trace_nonneg).2.symm,(Complex.nonneg_iff.mp hy.trace_nonneg).2.symm]
    ring
  refine ⟨hc,hp,?_,?_,ht,?_⟩
  · change (A ⊗ₖ A - W).PosSemidef
    rw [hA]
    exact ((haz.kronecker hz).add (ha.kronecker hax)).add (hya.kronecker hx)
  · change (B ⊗ₖ B - W).PosSemidef
    rw [hB]
    exact ((hz.kronecker hbz).add (hby.kronecker hb)).add (hy.kronecker hxb)
  · change Z.trace.re^2 < W.trace.re
    rw [ht]
    exact lt_add_of_pos_right _ (mul_pos hc (mul_pos (mask_trace_pos hy hny) (mask_trace_pos hx hnx)))

theorem mask_gain (ha : A.PosSemidef) (hb : B.PosSemidef) (hz : Z.PosSemidef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hnx : X ≠ 0) (hny : Y ≠ 0)
    (hax : (A-Z-X).PosSemidef) (hby : (B-Z-Y).PosSemidef)
    (hu : 0 < u) (hv : 0 < v)
    (hay : (A-(u:ℂ) • Y).PosSemidef) (hbx : (B-(v:ℂ) • X).PosSemidef) :
    Z.trace.re < commonRoot A B := by
  obtain ⟨_,hw,hA,hB,_,ht⟩ := mask_gain_tensor ha hb hz hx hy hnx hny hax hby hu hv hay hbx
  obtain ⟨s,hs,he⟩ := (profile_min ha hb).1
  have hp := (root_tensor_exact ha hb ha hb).2.mpr ⟨s,hs,he,he⟩
  have hl := trace_le_root (ha.kronecker ha) (hb.kronecker hb) ⟨_,hw,hA,hB,rfl⟩
  rw [hp] at hl
  have hs' := ht.trans_le hl
  by_contra! h
  exact hs'.not_ge (by simpa only [sq] using pow_le_pow_left₀ (psd_root_nn ha hb) h 2)

end QuantumCommon