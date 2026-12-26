import Window

noncomputable section
namespace LieMemory
open Matrix Module
variable {d : ℕ} {G W : Submodule ℝ (Space d)} {C H : Space d}

def traceDual (W : Submodule ℝ (Space d)) : Space d →ₗ[ℝ] (W →ₗ[ℝ] ℝ) where
  toFun X := {
    toFun Y := (X * (Y : Space d)).trace.re
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [Matrix.add_mul]
  map_smul' := by intros; ext; simp

theorem trace_split (herm : W ≤ hermitianPart d) (H : Space d) :
    ∃ U ∈ W, ∀ X ∈ W, ((H-U)*X).trace.re = 0 := by
  let f := (traceDual W).comp W.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    exact self_pair_zero (herm x.property) (show ((x : Space d) * x).trace.re = 0 from
      congrArg (fun g : W →ₗ[ℝ] ℝ => g x) hx)
  have sur : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).mp inj
  obtain ⟨u,hu⟩ := sur (traceDual W H)
  refine ⟨u,u.property,fun x hx => ?_⟩
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,sub_eq_zero]
  exact congrArg (fun g : W →ₗ[ℝ] ℝ => g ⟨x,hx⟩) hu.symm

theorem action_sub_left (A B X : Space d) :
    action (A-B) X = action A X - action B X := by
  change Complex.I • ((A-B)*X-X*(A-B)) = Complex.I • (A*X-X*A) - Complex.I • (B*X-X*B)
  rw [← smul_sub,Matrix.sub_mul,Matrix.mul_sub]
  congr 1
  abel

theorem swap_action (A B : Space d) : action A B = -action B A := by
  change Complex.I • (A*B-B*A) = -(Complex.I • (B*A-A*B))
  rw [← smul_neg,neg_sub]

theorem central_of_orthogonal (herm : W ≤ hermitianPart d) (cl : ClosedUnderAction W)
    (stable : ∀ w ∈ W, action C w ∈ W) (orth : ∀ w ∈ W, (C*w).trace.re = 0) :
    ∀ w ∈ W, C*w = w*C := by
  intro w hw
  have hm : action w C ∈ W := by rw [swap_action]; exact W.neg_mem (stable w hw)
  have e : action w C = 0 := by
    apply self_pair_zero (herm hm)
    rw [skew_trace,Complex.neg_re,orth _ (cl w hw _ hm),neg_zero]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left Complex.I_ne_zero)).symm

theorem construct_center (sub : W ≤ G) (herm : W ≤ hermitianPart d)
    (cl : ClosedUnderAction W) (stable : ∀ w ∈ W, action H w ∈ W)
    (hH : H ∈ G) (span : ∀ X ∈ G, ∃ r : ℝ, ∃ w ∈ W, X = r • H + w) :
    ∃ C, Decomposition G W C H ∧ ∀ w ∈ W, (C*w).trace.re = 0 := by
  obtain ⟨u,hu,e⟩ := trace_split herm H
  refine ⟨H-u,⟨sub,central_of_orthogonal herm cl ?_ e,G.sub_mem hH (sub hu),?_,?_⟩,e⟩
  · intro w hw
    rw [action_sub_left]
    exact W.sub_mem (stable w hw) (cl u hu w hw)
  · intro x hx
    obtain ⟨r,w,hw,rfl⟩ := span x hx
    refine ⟨r,r • u + w,W.add_mem (W.smul_mem _ hu) hw,?_⟩
    rw [smul_sub]
    abel
  · rwa [sub_sub_cancel]

end LieMemory
