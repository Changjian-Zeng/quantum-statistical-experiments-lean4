import MixtureEffect

noncomputable section
namespace FlagMixture
open Matrix QuantumFlags FlagSlopes FlagCompletion Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1350000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {T U V : Matrix O O ℂ} {d : ℝ}

omit [Fintype O] [DecidableEq O] in
theorem blend_same (d : ℝ) (U : Matrix O O ℂ) : blend d U U = U := by
  rw [blend,← add_smul,sub_add_cancel,one_smul]

omit [DecidableEq O] in
theorem blend_channel (t : CommonChannel X Y T V) (u : CommonChannel X Y U V)
    (hd : 0 ≤ d) (hd' : d ≤ 1) : CommonChannel X Y (blend d T U) V := by
  obtain ⟨R,fr,K,tp,x,y⟩ := t
  obtain ⟨S,fs,L,tq,a,b⟩ := u
  let F : R ⊕ S → Matrix O I ℂ := Sum.elim
    (fun r => √(1-d) • K r) (fun s => √d • L s)
  have h := sub_nonneg.mpr hd'
  have act (Z : Matrix I I ℂ) :
      ∑ i, F i * Z * (F i)ᴴ = blend d (applyFamily K Z) (applyFamily L Z) := by
    simp only [F,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt h,mul_self_sqrt hd,
      ← Finset.smul_sum,blend,applyFamily]
  refine ⟨R ⊕ S,inferInstance,F,?_,?_,?_⟩
  · simp only [F,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt h,mul_self_sqrt hd,
      ← Finset.smul_sum,tp,tq,← add_smul,sub_add_cancel,one_smul]
  · rw [act,applyFamily,applyFamily,x,a]
  rw [act,applyFamily,applyFamily,y,b,blend_same]

theorem blend_return (t : HasPureReturn X Y T V) (u : CommonChannel X Y U V)
    (hd : 0 ≤ d) (hd' : d ≤ 1) : HasPureReturn X Y (blend d T U) V := by
  obtain ⟨J,H,fj,dj,fh,dh,p,q,x,y,hf,h⟩ := t
  let A := rayState p x
  let B := rayState q y
  have swap : CommonChannel (U ⊗ₖ A) (V ⊗ₖ B) (A ⊗ₖ U) (B ⊗ₖ V) :=
    channel_reindex (Equiv.prodComm _ _)
      (fun _ _ => mul_comm _ _) (fun _ _ => mul_comm _ _)
  have e : A ⊗ₖ blend d T U = blend d (A ⊗ₖ T) (A ⊗ₖ U) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [kronecker_apply,blend,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  exact ⟨J,H,fj,dj,fh,dh,p,q,x,y,hf,show CommonChannel _ _ (A ⊗ₖ blend d T U) _ from
    e.symm ▸ blend_channel h (channel_comp (channel_keep u A B) swap) hd hd'⟩

end FlagMixture
