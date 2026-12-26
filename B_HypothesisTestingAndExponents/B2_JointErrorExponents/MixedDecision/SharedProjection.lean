import FoldedAbelian

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  {A B : Mat H} {d n : ℕ} {P Q : Mat (Fin d)}

omit [DecidableEq H] in
theorem matrix_projection_range (ha : A * A = A) (hb : B * B = B) (hc : Commute A B) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin ⊓
      LinearMap.range B.mulVecLin := by
  ext x
  rw [Submodule.mem_inf,LinearMap.mem_range,LinearMap.mem_range,LinearMap.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨⟨B *ᵥ y,?_⟩,⟨A *ᵥ y,?_⟩⟩
    · change A *ᵥ B *ᵥ y = _
      rw [Matrix.mulVec_mulVec]
      rfl
    change B *ᵥ A *ᵥ y = _
    rw [Matrix.mulVec_mulVec,hc.eq]
    rfl
  rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
  change A *ᵥ y = x at hy
  change B *ᵥ z = x at hz
  refine ⟨x,?_⟩
  change (A*B) *ᵥ x = x
  rw [← Matrix.mulVec_mulVec,← hz,Matrix.mulVec_mulVec (M := B) (N := B),hb,hz,
    ← hy,Matrix.mulVec_mulVec (M := A) (N := A),ha]

omit [DecidableEq H] in
theorem matrix_projection_pair (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A * A = A) (hb : B * B = B) (hc : Commute A B) :
    (A*B).IsHermitian ∧ (A*B)*(A*B) = A*B ∧ (A*B).PosSemidef ∧ A*B ≤ A ∧ A*B ≤ B := by
  have hh : (A*B).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,hA.eq,hB.eq,hc.eq]
  have hl : A * (A*B) = A*B := by rw [← Matrix.mul_assoc,ha]
  have hr : B * (A*B) = A*B := by
    rw [← Matrix.mul_assoc,← hc.eq,Matrix.mul_assoc,hb]
  have hi : (A*B)*(A*B) = A*B := by rw [Matrix.mul_assoc,hr,hl]
  have hp (T : Mat H) (ht : T.IsHermitian) (he : T * T = T) : T.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self T
    rwa [ht.eq,he] at h
  have hu (T : Mat H) (ht : T.IsHermitian) (he : T*T=T) (hg : T*(A*B) = A*B) :
      A*B ≤ T := by
    apply sub_nonneg.mp
    have hg' : (A*B)*T = A*B := by
      have hz := congrArg Matrix.conjTranspose hg
      rwa [conjTranspose_mul,hh.eq,ht.eq] at hz
    apply (hp _ (ht.sub hh) ?_).nonneg
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,he,hg,hg',hi,sub_self,sub_zero]
  exact ⟨hh,hi,hp _ hh hi,hu A hA ha hl,hu B hB hb hr⟩

variable {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

theorem retained_idem (t : ℝ) (i : I) :
    retainedProjector hx w t i * retainedProjector hx w t i = retainedProjector hx w t i :=
  group_idempotent (source_grouped (basis_normal hx) (rowLevels hx w) t) i

theorem coupled_projection (t : ℝ) {i j : I} (hc : Commute (X i) (X j)) :
    let L := retainedProjector hx w t i
    let R := retainedProjector hx w t j
    let J := L*R
    Commute L R ∧ J.IsHermitian ∧ J*J = J ∧ J.PosSemidef ∧ J ≤ L ∧ J ≤ R ∧
      LinearMap.range J.mulVecLin = LinearMap.range L.mulVecLin ⊓ LinearMap.range R.mulVecLin ∧
      Commute J (X i) ∧ Commute J (X j) := by
  have h := retained_commute_pair hx w t hc
  have ha := retained_idem hx w t i
  have hb := retained_idem hx w t j
  obtain ⟨a,b,c,e,f⟩ := matrix_projection_pair (retained_positive hx w t i).isHermitian
    (retained_positive hx w t j).isHermitian ha hb h
  refine ⟨h,a,b,c,e,f,matrix_projection_range ha hb h,?_,?_⟩
  · exact (retained_commute_one hx w t i (Commute.refl _)).mul_left
      (retained_commute_one hx w t j hc.symm)
  exact (retained_commute_one hx w t i hc).mul_left
    (retained_commute_one hx w t j (Commute.refl _))

end MultipleDecisions
