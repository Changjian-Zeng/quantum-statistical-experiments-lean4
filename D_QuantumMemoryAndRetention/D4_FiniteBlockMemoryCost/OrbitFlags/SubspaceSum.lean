import Delivery

noncomputable section
namespace LieMemory
open Module Submodule
open scoped InnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : I → End ℂ E} {P Q : Submodule ℂ E}

def Preserves (T : I → End ℂ E) (P : Submodule ℂ E) :=
  ∀ i, ∀ x ∈ P, T i x ∈ P

def AdjointClosed (T : I → End ℂ E) :=
  ∀ i, ∃ j, ∀ x y, ⟪x, T i y⟫_ℂ = ⟪T j x, y⟫_ℂ

def SimplePiece (T : I → End ℂ E) (P : Submodule ℂ E) :=
  P ≠ ⊥ ∧ Preserves T P ∧
  ∀ Q : Submodule ℂ E, Q ≤ P → Preserves T Q → Q = ⊥ ∨ Q = P

omit [FiniteDimensional ℂ E] in
theorem orthogonal_preserves (h : AdjointClosed T) (s : Preserves T P) :
    Preserves T Pᗮ := by
  intro i x hx
  obtain ⟨j,e⟩ := h i
  rw [mem_orthogonal] at hx ⊢
  exact fun y hy => (e y x).trans (hx _ (s j y hy))

omit [FiniteDimensional ℂ E] in
theorem meet_preserves (p : Preserves T P) (q : Preserves T Q) :
    Preserves T (P ⊓ Q) :=
  fun i x hx => ⟨p i x hx.1,q i x hx.2⟩

theorem proj_in (P : Submodule ℂ E) (x : E) : P.starProjection x ∈ P := by
  rw [starProjection_apply]
  exact Subtype.property _

theorem project_sub (p : Q ≤ P) (x : E) :
    Q.starProjection x + (P ⊓ Qᗮ).starProjection x = P.starProjection x := by
  let R := P ⊓ Qᗮ
  have h : P.starProjection x - Q.starProjection x ∈ R := by
    refine ⟨P.sub_mem (proj_in P x) (p (proj_in Q x)), ?_⟩
    rw [show P.starProjection x - Q.starProjection x =
      (x - Q.starProjection x) - (x - P.starProjection x) by abel]
    exact Qᗮ.sub_mem (sub_starProjection_mem_orthogonal x)
      ((orthogonal_le p) (sub_starProjection_mem_orthogonal x))
  have e : x - (P.starProjection x - Q.starProjection x) ∈ Rᗮ := by
    rw [show x - (P.starProjection x - Q.starProjection x) =
      (x - P.starProjection x) + Q.starProjection x by abel]
    refine Rᗮ.add_mem ((orthogonal_le (show R ≤ P from inf_le_left))
      (sub_starProjection_mem_orthogonal x)) ?_
    exact (orthogonal_le (show R ≤ Qᗮ from inf_le_right))
      (by rw [orthogonal_orthogonal]; exact proj_in Q x)
  have w : R.starProjection x = P.starProjection x - Q.starProjection x := by
    have f := starProjection_eq_self_iff.mpr e
    have g := starProjection_add_starProjection_orthogonal (K := R)
      (x - (P.starProjection x - Q.starProjection x))
    rw [f, add_eq_right,map_sub,starProjection_eq_self_iff.mpr h] at g
    exact sub_eq_zero.mp g
  change Q.starProjection x + R.starProjection x = _
  rw [w]
  abel

omit [FiniteDimensional ℂ E] in
theorem smaller_meet (p : Q ≤ P) (h : Q ≠ ⊥) : P ⊓ Qᗮ < P := by
  refine lt_of_le_not_ge inf_le_left fun l => h ?_
  have t : Q ≤ Qᗮ := p.trans (l.trans inf_le_right)
  exact eq_bot_iff.mpr ((le_inf le_rfl t).trans (inf_orthogonal_eq_bot Q).le)

theorem splitting (a : AdjointClosed T) (p : Preserves T P) :
    ∃ (n : ℕ) (W : Fin n → Submodule ℂ E),
      (∀ i, W i ≤ P ∧ SimplePiece T (W i)) ∧
      ∀ x, ∑ i, (W i).starProjection x = P.starProjection x := by
  classical
  induction P using WellFounded.induction
    (measure (fun S : Submodule ℂ E => finrank ℂ S)).wf with
  | h P ih =>
    by_cases z : P = ⊥
    · subst P
      exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun x => by simp⟩
    by_cases d : ∀ Q : Submodule ℂ E, Q ≤ P → Preserves T Q → Q = ⊥ ∨ Q = P
    · exact ⟨1,fun _ => P,fun _ => ⟨le_rfl,z,p,d⟩,fun x => by simp⟩
    push Not at d
    obtain ⟨Q,hq,s,hn,hne⟩ := d
    obtain ⟨m,F,f,hf⟩ := ih Q (finrank_lt_finrank_of_lt (lt_of_le_of_ne hq hne)) s
    obtain ⟨n,G,g,hg⟩ := ih (P ⊓ Qᗮ) (finrank_lt_finrank_of_lt (smaller_meet hq hn))
      (meet_preserves p (orthogonal_preserves a s))
    refine ⟨m+n,Fin.append F G,?_,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact ⟨(f j).1.trans hq,(f j).2⟩
      · rw [Fin.append_right]
        exact ⟨(g j).1.trans inf_le_left,(g j).2⟩
    · intro x
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,hf,hg,project_sub hq]

end LieMemory
