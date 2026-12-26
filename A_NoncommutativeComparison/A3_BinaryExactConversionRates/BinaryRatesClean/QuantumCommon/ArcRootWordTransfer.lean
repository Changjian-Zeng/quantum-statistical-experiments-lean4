import QuantumCommon.ArcRootWordDual

/-! The transfer defined by duality on the two projected algebras. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1900000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

theorem arcRoot_transfer (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) :
    let Q := mpow (Y u) (1/2)
    ∃ T : Sq I →ₗ[ℂ] Sq J,
      (∀ H, ∃ A, ArcRootLink X Y u A (T H)) ∧
      (∀ H A B, ArcRootLink X Y u A B → (B * (Q * T H * Q)).trace = (A * H).trace) ∧
      (∀ H, T Hᴴ = (T H)ᴴ) ∧
      (∀ i, Q * T (X i) * Q = Y i) := by
  intro Q
  let e := LinearEquiv.ofBijective (arcRootGram X Y u) (arcRootGram_bijective hx hy he)
  let k := e.symm.toLinearMap.comp (arcRootInput X Y u)
  let T := ((LinearMap.snd ℂ (Sq I) (Sq J)).comp (arcRootGraph X Y u).subtype).comp k
  have hg (H : Sq I) : ArcRootLink X Y u (k H).val.1 (T H) := arcRoot_graph_mem (k H)
  have ht (H A : Sq I) (B : Sq J) (h : ArcRootLink X Y u A B) :
      (B * (Q * T H * Q)).trace = (A * H).trace := by
    have he' : arcRootGram X Y u (k H) = arcRootInput X Y u H := e.apply_symm_apply _
    exact DFunLike.congr_fun he' (⟨(A,B),h⟩ : arcRootGraph X Y u)
  have hq : Q.PosDef := mpow_posDef (hy u).1 _
  have unique (H A : Sq I) (B : Sq J) (h : ArcRootLink X Y u A B)
      (g : ∀ C D, ArcRootLink X Y u C D → (D * (Q * B * Q)).trace = (C * H).trace) :
      T H = B := by
    apply sub_eq_zero.mp
    apply arcRoot_gram_zero hq
    have f := ((hg H).sub h).star hx hy
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,ht H _ _ f,g _ _ f,sub_self]
  refine ⟨T,fun H => ⟨_,hg H⟩,ht,?_,?_⟩
  · intro H
    apply unique Hᴴ _ _ ((hg H).star hx hy)
    intro C D h
    have g := congrArg star (ht H _ _ (h.star hx hy))
    rw [← trace_conjTranspose,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
      hq.1.eq, trace_mul_comm _ D,trace_mul_comm _ C] at g
    simpa only [Matrix.mul_assoc] using g
  · intro i
    have h := ArcRootLink.relative (u := u) hx hy i
    have f := unique (X i) _ _ h (fun C D g => by
      rw [← g.gram hx hy he h,indexRelative_inverse (hx u).1])
    rw [f]
    exact indexRelative_inverse (hy u).1 _

end QuantumCommon
