import AcrossSum

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {D O J I : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {s : ℝ}

theorem drop_unit (O J : Type) [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    [Nonempty J] (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :
    Full (partialChannel O J) 1 1 s (log (Fintype.card J)) := by
  obtain ⟨P,v,p,pt,_,_⟩ := unit_spectrum (Matrix.PosSemidef.one : (1:Sq J).PosSemidef)
  have h := drop_full p pt (d := fun _ => 1) (fun _ => one_pos) lo hi ne (1:Sq O)
  simpa [binEval,p.total,one_kronecker_one] using h

omit [DecidableEq D] [Fintype O] [DecidableEq O] in
theorem amp_isometry_block (A : Matrix O D ℂ) (T : Sq (I × D)) (i j : I) :
    (((1:Sq I) ⊗ₖ A) * T * ((1:Sq I) ⊗ₖ A)ᴴ).submatrix (Prod.mk i) (Prod.mk j) =
      A * T.submatrix (Prod.mk i) (Prod.mk j) * Aᴴ := by
  ext a b : 1
  rw [conjTranspose_kronecker,conjTranspose_one]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem isometry_bound [Nonempty J] (Φ : CPTPMap D O) {A : Matrix (O × J) D ℂ}
    (ha : Aᴴ * A = 1)
    (e : ∀ X, (partialChannel O J).apply (A*X*Aᴴ) = Φ.apply X)
    (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :
    Full Φ 1 1 s (log (Fintype.card J)) := by
  intro I _ _ T ht
  let V := (1:Sq I) ⊗ₖ A
  have hv : Vᴴ * V = 1 := by
    rw [show V = (1:Sq I) ⊗ₖ A from rfl,conjTranspose_kronecker,conjTranspose_one,
      ← mul_kronecker_mul,Matrix.one_mul,ha,one_kronecker_one]
  have k : (amp I (partialChannel O J)).apply (V*T*Vᴴ) = (amp I Φ).apply T := by
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    rw [amp_apply,amp_apply,amp_isometry_block,e]
  have h := drop_unit O J lo hi ne I _ (ht.mul_mul_conjTranspose_same V)
  simp only [one_kronecker_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,k,
    gauge_iso hv ht hi] at h ⊢
  exact h

variable (Φ : CPTPMap D O)

def channelIso : Matrix (O × (Fin Φ.krausLen ⊕ Unit)) D ℂ :=
  Matrix.of fun x j => Sum.elim (fun k => Φ.kraus k x.1 j) (fun _ => 0) x.2

theorem channelIso_norm : (channelIso Φ)ᴴ * channelIso Φ = 1 := by
  ext a b : 1
  have h := congrArg (fun M : Sq D => M a b) Φ.trace_preserving
  rw [Matrix.sum_apply] at h
  simp [channelIso,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [Finset.sum_comm]
  simpa [Matrix.mul_apply] using h

theorem channelIso_apply (X : Sq D) :
    (partialChannel O (Fin Φ.krausLen ⊕ Unit)).apply
      (channelIso Φ * X * (channelIso Φ)ᴴ) = Φ.apply X := by
  ext a b : 1
  rw [partial_apply,CPTPMap.apply,CPMap.apply,Matrix.sum_apply]
  simp [weightedPartial,Matrix.one_apply,ite_mul,Fintype.sum_sum_type,Matrix.mul_apply,channelIso]

theorem channel_bound_log (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :
    Full Φ (1:Sq D) (1:Sq O) s (log ((Φ.krausLen:ℝ)+1)) := by
  simpa using isometry_bound Φ (channelIso_norm Φ) (channelIso_apply Φ) lo hi ne

theorem channel_bound (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0) :
    ∃ t : ℝ, Full Φ (1:Sq D) (1:Sq O) s t :=
  ⟨_,channel_bound_log Φ lo hi ne⟩

end SingleSign

#print axioms SingleSign.drop_unit
#print axioms SingleSign.amp_isometry_block
#print axioms SingleSign.isometry_bound
#print axioms SingleSign.channelIso
#print axioms SingleSign.channelIso_norm
#print axioms SingleSign.channelIso_apply
#print axioms SingleSign.channel_bound_log
#print axioms SingleSign.channel_bound
