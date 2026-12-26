import Product

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
namespace QCert

/-- Partial trace over the leading factor, as a sum of principal blocks. -/
def discard (I J : Type) [Fintype I] : Sq (I × J) →ₗ[ℂ] Sq J where
  toFun M := ∑ i : I, M.submatrix (Prod.mk i) (Prod.mk i)
  map_add' M N := by
    rw [← Finset.sum_add_distrib]
    rfl
  map_smul' c M := by
    rw [RingHom.id_apply, Finset.smul_sum]
    rfl

theorem discard_ptp (I J : Type) [Fintype I] [Fintype J] :
    PTP (discard I J) := by
  constructor
  · intro M h
    change (∑ i : I, M.submatrix (Prod.mk i) (Prod.mk i)).PosSemidef
    exact (Finset.sum_nonneg fun i _ => (h.submatrix (Prod.mk i)).nonneg).posSemidef
  · intro M
    change (∑ i : I, M.submatrix (Prod.mk i) (Prod.mk i)).trace = M.trace
    rw [trace_sum]
    simp only [Matrix.trace, Matrix.diag_apply,Fintype.sum_prod_type,submatrix_apply]

theorem discard_tensor {I J : Type} [Fintype I] (A : Sq I) (B : Sq J) :
    discard I J (A ⊗ₖ B) = A.trace • B := by
  change (∑ i : I, (A ⊗ₖ B).submatrix (Prod.mk i) (Prod.mk i)) = _
  have he (i : I) : (A ⊗ₖ B).submatrix (Prod.mk i) (Prod.mk i) = A i i • B := by
    ext j k
    rfl
  simp_rw [he]
  rw [← Finset.sum_smul]
  rfl

theorem ptp_comp {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {T : Sq I →ₗ[ℂ] Sq J} {D : Sq J →ₗ[ℂ] Sq K} (hd : PTP D) (ht : PTP T) :
    PTP (D.comp T) :=
  ⟨fun M h => hd.1 _ (ht.1 M h), fun M => (hd.2 (T M)).trans (ht.2 M)⟩

/-- The same trace-preserving map works simultaneously for every trace-one
    factor. It therefore also transports a positive error decomposition. -/
theorem truncate_exists (I : Type) [Fintype I] {k m : ℕ} (h : k ≤ m) :
    ∃ D : Sq (IxPow I m) →ₗ[ℂ] Sq (IxPow I k), PTP D ∧
      ∀ A : Sq I, A.trace = 1 → D (tpow A m) = tpow A k := by
  induction h with
  | refl => exact ⟨LinearMap.id,⟨fun _ h => h, fun _ => rfl⟩,fun _ _ => rfl⟩
  | @step m _ ih =>
    obtain ⟨D,hd,he⟩ := ih
    refine ⟨D.comp (discard I (IxPow I m)),ptp_comp hd (discard_ptp _ _),?_⟩
    intro A ha
    change D (discard I (IxPow I m) (A ⊗ₖ tpow A m)) = tpow A k
    rw [discard_tensor,ha,one_smul,he A ha]

/-- A trace-error decomposition at the full output length suffices.
    Only the retained length enters the lower spectral bound. -/
theorem common_truncated {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {R S L : Sq I} {A B C : Sq J} {n m k : ℕ} {b δ : ℝ}
    {T : Sq (IxPow I n) →ₗ[ℂ] Sq (IxPow J m)} {P N : Sq (IxPow J m)}
    (ht : PTP T) (hr : T (tpow R n) - tpow A m = P-N) (hs : T (tpow S n) = tpow B m)
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hl : L.PosSemidef) (hlr : (R-L).PosSemidef) (hls : (S-L).PosSemidef)
    (ha1 : A.trace = 1) (hb1 : B.trace = 1)
    (hp : P.PosSemidef) (hn : N.PosSemidef) (herr : P.trace.re ≤ δ)
    (hb : 0 ≤ b) (hfloor : (A - (b:ℂ) • 1).PosSemidef)
    (hkm : k ≤ m) (hδ : δ ≤ b^k) :
    L.trace.re ^ n ≤ 2 * C.trace.re ^ k := by
  obtain ⟨D,hd,hdp⟩ := truncate_exists J hkm
  have hdiff := congrArg D hr
  rw [map_sub,map_sub,hdp A ha1] at hdiff
  have htrace : (D P).trace.re ≤ δ := by rwa [hd.2 P]
  have htwo := slack_two (hd.1 _ hp) (hd.1 _ hn) hdiff htrace (tpow_floor hb hfloor k) hδ
  have hex : (D.comp T) (tpow S n) = tpow B k := by
    rw [LinearMap.comp_apply,hs,hdp B hb1]
  refine common_tpow_slack (k := 2) (ptp_comp hd ht) ?_ hex ha hc he hl hlr hls (by norm_num)
  simpa only [Complex.ofReal_ofNat, LinearMap.comp_apply] using htwo

end QCert
#print axioms QCert.discard
#print axioms QCert.discard_ptp
#print axioms QCert.discard_tensor
#print axioms QCert.ptp_comp
#print axioms QCert.truncate_exists
#print axioms QCert.common_truncated
