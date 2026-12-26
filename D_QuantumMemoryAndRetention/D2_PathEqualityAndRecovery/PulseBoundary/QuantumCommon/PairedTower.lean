import QuantumCommon.PairedTop
import QuantumCommon.PairedPower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

theorem top_reindex (e : ι ≃ τ) (A P : Matrix τ τ ℂ)
    (h : capturesTop (A.submatrix e e) (P.submatrix e e)) : capturesTop A P := by
  have undo (M : Matrix τ τ ℂ) : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j; simp
  have ha := h.1.submatrix e.symm
  have hb := h.2.1.submatrix e.symm
  rw [undo] at ha
  have hsub : (1 - A.submatrix e e).submatrix e.symm e.symm =
      (1 : Matrix ι ι ℂ).submatrix e.symm e.symm - (A.submatrix e e).submatrix e.symm e.symm := rfl
  rw [hsub,submatrix_one_equiv,undo] at hb
  refine ⟨ha,hb,?_⟩
  intro x hx
  have eq (M : Matrix τ τ ℂ) : M.submatrix e e *ᵥ (x ∘ e) = (M *ᵥ x) ∘ e := by
    funext i
    exact e.sum_comp (fun j => M (e i) j * x j)
  have he := h.2.2 (x ∘ e) (by rw [eq,hx])
  rw [eq] at he
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact congrFun he i

theorem top_tower {A P : Matrix ι ι ℂ} {B Q : Matrix τ τ ℂ}
    (ha : capturesTop A P) (hb : capturesTop B Q) (n : ℕ) :
    capturesTop (tensorPowerMat A n ⊗ₖ B) (tensorPowerMat P n ⊗ₖ Q) := by
  induction n with
  | zero =>
    have he (C : Matrix ι ι ℂ) : tensorPowerMat C 0 = 1 := by
      ext i j
      simp [tensorPowerMat_apply,Matrix.one_apply,Subsingleton.elim i j]
    rw [he,he]
    apply top_product _ hb
    exact ⟨Matrix.PosSemidef.one, by rw [sub_self];exact Matrix.PosSemidef.zero,
      fun _ _ => one_mulVec _⟩
  | succ n ih =>
    apply top_reindex (splitFirst ι τ n)
    rw [wordProduct_succ,wordProduct_succ]
    exact top_product ha ih

omit [Fintype ι] [DecidableEq ι] [DecidableEq τ] in
theorem layerPower_range (A : Matrix ι τ ℂ) (n : ℕ) :
    layerPower A n * (layerPower A n)ᴴ = tensorPowerMat (A * Aᴴ) n := by
  ext u v
  simp only [Matrix.mul_apply,tensorPowerMat_apply,layerPower, conjTranspose_apply,
    of_apply, RCLike.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j l => A (u j) l * star (A (v j) l))).symm

omit [Fintype τ] [DecidableEq τ] in
theorem top_full_columns {A P : Matrix ι ι ℂ} (ha : capturesTop A P)
    {c : ℂ} (hc : c ≠ 0) (V : Matrix ι τ ℂ) (he : (c • A) * V = c • V) :
    P * V = V := by
  rw [Matrix.smul_mul] at he
  have hv := smul_right_injective _ hc he
  ext i j
  exact congrFun (ha.2.2 (fun l => V l j) (funext fun l =>
    congrArg (fun M => M l j) hv)) i

end QuantumCommon
