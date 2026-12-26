import SubspaceSum

noncomputable section
namespace LieMemory
open Submodule Module Matrix
open scoped InnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : I → End ℂ E} {P : Submodule ℂ E}

theorem commutes_projector (a : AdjointClosed T) (p : Preserves T P) (i : I) (x : E) :
    P.starProjection (T i x) = T i (P.starProjection x) := by
  have h := starProjection_add_starProjection_orthogonal (K := P)
    (T i (x - P.starProjection x))
  rw [starProjection_eq_self_iff.mpr (orthogonal_preserves a p i _
    (sub_starProjection_mem_orthogonal x)), add_eq_right,map_sub,map_sub,
    starProjection_eq_self_iff.mpr (p i _ (proj_in P x))] at h
  exact sub_eq_zero.mp h

omit [FiniteDimensional ℂ E] in
theorem simple_restrict (q : SimplePiece T P) (U : Submodule ℂ P)
    (h : ∀ i, ∀ x ∈ U, (T i).restrict (q.2.1 i) x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have le : U.map P.subtype ≤ P := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have stable : Preserves T (U.map P.subtype) := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨_,h i x hx,rfl⟩
  rcases q.2.2 _ le stable with z|t
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have e : P.subtype x ∈ U.map P.subtype := ⟨_,hx,rfl⟩
    rw [z,mem_bot] at e
    rw [mem_bot]
    exact Subtype.ext e
  · right
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y,hy,e⟩ := (show (x : E) ∈ U.map P.subtype by rw [t]; exact x.property)
    exact (show y = x from Subtype.ext e) ▸ hy

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev VectorSpace (ι : Type) := EuclideanSpace ℂ ι

def matrixProjection (P : Submodule ℂ (VectorSpace ι)) : Matrix ι ι ℂ :=
  toEuclideanLin.symm P.starProjection.toLinearMap

theorem acts_projection (P : Submodule ℂ (VectorSpace ι)) (x : VectorSpace ι) :
    toEuclideanLin (matrixProjection P) x = P.starProjection x := by
  rw [matrixProjection,LinearEquiv.apply_symm_apply]
  rfl

theorem matrix_act_mul (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) (x : VectorSpace ι) :
    toEuclideanLin (U*V) x = toEuclideanLin U (toEuclideanLin V x) :=
  LinearMap.congr_fun (toLpLin_mul 2 2 2 U V) x

theorem projection_idem (P : Submodule ℂ (VectorSpace ι)) :
    matrixProjection P * matrixProjection P = matrixProjection P := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [matrix_act_mul,acts_projection,acts_projection]
  exact starProjection_eq_self_iff.mpr (proj_in P x)

theorem projection_adjoint (P : Submodule ℂ (VectorSpace ι)) :
    (matrixProjection P)ᴴ = matrixProjection P := by
  apply isSymmetric_toEuclideanLin_iff.mp
  intro x y
  rw [acts_projection,acts_projection]
  exact inner_starProjection_left_eq_right P x y

theorem projection_complete {n : ℕ} (W : Fin n → Submodule ℂ (VectorSpace ι))
    (h : ∀ x, ∑ i, (W i).starProjection x = x) :
    ∑ i, matrixProjection (W i) = 1 := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [map_sum,LinearMap.sum_apply]
  simp only [acts_projection,h]
  change x = (Matrix.toLpLin 2 2 (1 : Matrix ι ι ℂ)) x
  simp

theorem projection_comm (P : Submodule ℂ (VectorSpace ι)) (A : Matrix ι ι ℂ)
    (h : ∀ x, P.starProjection (toEuclideanLin A x) = toEuclideanLin A (P.starProjection x)) :
    matrixProjection P * A = A * matrixProjection P := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [matrix_act_mul,matrix_act_mul,acts_projection,acts_projection,h]

theorem projection_factor_bound (P : Submodule ℂ (VectorSpace ι))
    (b : finrank ℂ P ≤ Fintype.card κ) :
    ∃ (U : Matrix ι κ ℂ) (V : Matrix κ ι ℂ), matrixProjection P = U * V := by
  let F := Fin (Fintype.card κ - finrank ℂ P) → ℂ
  have h : finrank ℂ (P × F) = finrank ℂ (VectorSpace κ) := by
    rw [finrank_prod,finrank_euclideanSpace]
    simp only [F,finrank_pi,Fintype.card_fin,Nat.add_sub_of_le b]
  let u := LinearEquiv.ofFinrankEq _ _ h
  let g : P →ₗ[ℂ] VectorSpace κ := u.toLinearMap.comp (LinearMap.inl ℂ P F)
  let f : VectorSpace κ →ₗ[ℂ] P := (LinearMap.fst ℂ P F).comp u.symm.toLinearMap
  have fg (z : P) : f (g z) = z := by
    change (u.symm (u (z,0))).1 = z
    rw [LinearEquiv.symm_apply_apply]
  let U := P.subtype.comp f
  let V := g.comp P.orthogonalProjectionOnto.toLinearMap
  refine ⟨toEuclideanLin.symm U,toEuclideanLin.symm V,?_⟩
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [acts_projection,matrix_act_mul,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  change P.starProjection x = (f (g (P.orthogonalProjectionOnto x)) : VectorSpace ι)
  rw [fg,starProjection_apply]

end LieMemory
