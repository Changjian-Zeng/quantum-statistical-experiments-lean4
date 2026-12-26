import QuantumCommon.ArcRootWordGraph

/-! Duality for the joint space of shifted words. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ} {A C : Sq I} {B D : Sq J}

def arcRootGraph (X : τ → Sq I) (Y : τ → Sq J) (u : τ) : Submodule ℂ (Sq I × Sq J) where
  carrier := {z | ArcRootLink X Y u z.1 z.2}
  zero_mem' := ArcRootLink.zero
  add_mem' := fun h g => ArcRootLink.add h g
  smul_mem' := fun c _ h => ArcRootLink.smul c h

theorem arcRoot_graph_mem (Z : arcRootGraph X Y u) : ArcRootLink X Y u Z.val.1 Z.val.2 :=
  Z.property

theorem arcRoot_gram_zero {Q : Sq I} (hq : Q.PosDef) (h : (Aᴴ * (Q * A * Q)).trace = 0) :
    A = 0 := by
  have hp := hq.posSemidef.conjTranspose_mul_mul_same A
  have he := positive_trace_product hp hq.posSemidef
  have hm : Aᴴ * Q * A = 0 := by
    apply hq.isUnit.mul_right_cancel
    rw [Matrix.zero_mul]
    apply he.2.mp
    simpa only [Matrix.mul_assoc] using h
  have hs := (mean_sqrt_products hq).1
  have hh := (mpow_posDef hq (1/2))
  have hz : ((mpow Q (1/2) * A)ᴴ * (mpow Q (1/2) * A)).trace = 0 := by
    rw [conjTranspose_mul,hh.1.eq,Matrix.mul_assoc,← Matrix.mul_assoc (mpow Q _),
      hs,← Matrix.mul_assoc,hm,trace_zero]
  apply hh.isUnit.mul_left_cancel
  rw [Matrix.mul_zero,trace_conjTranspose_mul_self_eq_zero_iff.mp hz]

private theorem arcRoot_symm_trace {R : Sq I} (hr : R.PosDef) (A C : Sq I) :
    (arcRootShift R (-1) A * C * R).trace =
      (A * (mpow R (1/2) * C * mpow R (1/2))).trace := by
  have h : R * mpow R (-1/2) = mpow R (1/2) := by
    conv_lhs => lhs; rw [← mpow_one hr]
    rw [← mpow_add hr,show (1:ℝ)+ -1/2 = 1/2 by norm_num]
  simp only [arcRootShift,Int.cast_neg,Int.cast_one,neg_neg,Matrix.mul_assoc]
  rw [trace_mul_comm (mpow R (-1/2))]
  simp only [Matrix.mul_assoc,h]

theorem ArcRootLink.gram (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l)
    (h : ArcRootLink X Y u A B) (g : ArcRootLink X Y u C D) :
    (A * (mpow (X u) (1/2) * C * mpow (X u) (1/2))).trace =
    (B * (mpow (Y u) (1/2) * D * mpow (Y u) (1/2))).trace := by
  rw [← arcRoot_symm_trace (hx u).1,← arcRoot_symm_trace (hy u).1]
  exact ((h.shift hx hy (-1)).mul g).trace he

def arcRootInput (X : τ → Sq I) (Y : τ → Sq J) (u : τ) :
    Sq I →ₗ[ℂ] Module.Dual ℂ (arcRootGraph X Y u) where
  toFun H := {
    toFun := fun v => (v.val.1 * H).trace
    map_add' := by intros; simp [Matrix.add_mul]
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [Matrix.mul_add]
  map_smul' := by intros; ext; simp

def arcRootGram (X : τ → Sq I) (Y : τ → Sq J) (u : τ) :
    arcRootGraph X Y u →ₗ[ℂ] Module.Dual ℂ (arcRootGraph X Y u) where
  toFun w := {
    toFun := fun v => (v.val.2 * (mpow (Y u) (1/2) * w.val.2 * mpow (Y u) (1/2))).trace
    map_add' := by intros; simp [Matrix.add_mul]
    map_smul' := by intros; simp }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (z.val.2 * (mpow (Y u) (1/2) * (x.val.2+y.val.2) * mpow (Y u) (1/2))).trace = _
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,trace_add]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change (z.val.2 * (mpow (Y u) (1/2) * (c • x.val.2) * mpow (Y u) (1/2))).trace = _
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul]
    rfl

theorem arcRootGram_bijective (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) :
    Function.Bijective (arcRootGram X Y u) := by
  have hi : Function.Injective (arcRootGram X Y u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h := (arcRoot_graph_mem w).star hx hy
    have e : (w.val.2ᴴ * (mpow (Y u) (1/2) * w.val.2 * mpow (Y u) (1/2))).trace = 0 :=
      DFunLike.congr_fun hw (⟨(w.val.1ᴴ,w.val.2ᴴ),h⟩ : arcRootGraph X Y u)
    apply Subtype.ext
    exact Prod.ext (arcRoot_gram_zero (mpow_posDef (hx u).1 _)
      ((h.gram hx hy he (arcRoot_graph_mem w)).trans e))
      (arcRoot_gram_zero (mpow_posDef (hy u).1 _) e)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]) (f := arcRootGram X Y u)).mp hi⟩

end QuantumCommon
