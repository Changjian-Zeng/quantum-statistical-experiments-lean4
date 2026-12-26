import QuantumCommon.WalkSupport
import QuantumCommon.WalkLift
import QuantumCommon.PolarPrefix

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- A single suffix register works for every suffix of the witness word.
Zero eigenvalues are allowed on the auxiliary side. -/
theorem walk_lift_family [NeZero d] [NeZero a] (hx : ∀ i, (X i).PosDef)
    (hd : ∀ i, (D i).PosSemidef) (w : List σ) (hw : walkMat D w ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ∃ m, 0 < m ∧ ∃ B : {t : List σ // t <:+ w} → Matrix (Fin m) (Fin m) ℂ,
      (∀ s, (B s).PosDef) ∧ ViaMemory k (fun s => walkSuffix X w s ⊗ₖ B s)
        (fun s => walkSuffix X w s ⊗ₖ B s) := by
  obtain ⟨m,hm,V,hv,hpd,hsup,H,hh⟩ := walk_initial hw
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r,L,hs,hr,hk,_,hc⟩ := memory_projections _ (fun i =>
    (hx i).posSemidef.kronecker (hd i)) h
  let Y := fun s => walkSuffix X w s ⊗ₖ walkSuffix D w s
  have hY (s) : (Y s).IsHermitian :=
    ((walk_gram_pd hx s.val).posSemidef.kronecker
      (posSemidef_conjTranspose_mul_self (walkMat D s.val))).isHermitian
  have hZ (j) : let Z := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V
                L j * (Z * Zᴴ) = (Z * Zᴴ) * L j := by
    dsimp only
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
    apply layer_support_commute _ (hk j) (walk_gram_commute (hk j) (hc j) w)
    · rw [← mul_kronecker_mul,one_mul]
      unfold walkGram
      rw [hsup]
    · refine ⟨(walkGram X w)⁻¹ ⊗ₖ H,?_⟩
      rw [← mul_kronecker_mul, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (walk_gram_pd hx w).isUnit)]
      unfold walkGram
      rw [hh]
    · simp only [IsHermitian,conjTranspose_kronecker,conjTranspose_one,
        conjTranspose_mul,conjTranspose_conjTranspose]
  have hh' := walk_aux Y V L hv hY hs hr (fun j s => walk_gram_commute (hk j) (hc j) s.val) hZ
  refine ⟨m,hm,(fun s => Vᴴ * walkSuffix D w s * V),fun s => walk_suffix_pd hpd s,?_⟩
  simpa only [Y,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one] using hh'

theorem walk_recover [NeZero d] (hx : ∀ i, (X i).PosDef)
    (w : List σ) (hw : ∀ i, i ∈ w)
    (h : ViaMemory k (walkSuffix X w) (walkSuffix X w)) : ViaMemory k X X := by
  have hp (s) : (walkSuffix X w s).PosSemidef := (walk_gram_pd hx s.val).posSemidef
  obtain ⟨r,L,hs,hr,_,_,hc⟩ := memory_projections _ hp h
  exact (memory_resolution_iff (NeZero.pos d) (fun i => (hx i).posSemidef)).mpr
    ⟨r,L,fun j => polar_prefix hx w hw (hc j),hr,hs⟩

end QuantumCommon
