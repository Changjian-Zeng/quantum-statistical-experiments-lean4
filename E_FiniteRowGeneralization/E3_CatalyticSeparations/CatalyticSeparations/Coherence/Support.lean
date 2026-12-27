import Coherence.Stationary
namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

lemma rightFactor {A B : Sq G} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    ∃ D : Sq G, A * D = B := by
  let f := A.mulVecLin
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := s.exists_extend
  have e (x : G → ℂ) : f (t (f x)) = f x := by
    have e₁ : t (f x) = s (f.rangeRestrict x) := DFunLike.congr_fun ht (f.rangeRestrict x)
    rw [e₁]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))
  let D := LinearMap.toMatrix' t
  have ed : D.mulVecLin = t := toLin'_toMatrix' t
  have he : B * D * A = B := by
    apply ext_of_mulVec_single
    intro i
    let x : G → ℂ := Pi.single i 1
    have hx : t (f x) - x ∈ LinearMap.ker f :=
      LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])
    have u := LinearMap.mem_ker.mp (h hx)
    rw [map_sub,sub_eq_zero] at u
    change (B * D * A).mulVecLin x = B.mulVecLin x
    rw [mulVecLin_mul, mulVecLin_mul, ed]
    exact u
  refine ⟨Dᴴ * B, ?_⟩
  simpa only [conjTranspose_mul,ha.eq,hb.eq] using congrArg Matrix.conjTranspose he

omit [DecidableEq G] in
lemma kerAdd {A B : Sq G} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    LinearMap.ker (A+B).mulVecLin ≤ LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  intro x hx
  change (A+B) *ᵥ x = 0 at hx
  have e : star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hx, dotProduct_zero]
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (ha.dotProduct_mulVec_nonneg x)
    (hb.dotProduct_mulVec_nonneg x)).mp e
  exact ⟨ha.dotProduct_mulVec_zero_iff.mp u, hb.dotProduct_mulVec_zero_iff.mp v⟩

theorem maximal [Nonempty G] (T : Sq G →ₗ[ℝ] Sq G)
    (pos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (tp : ∀ A, (T A).trace = A.trace) :
    ∃ ρ, ρ.PosSemidef ∧ ρ ≠ 0 ∧ T ρ = ρ ∧
      ∀ σ, σ.PosSemidef → T σ = σ → LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  classical
  let dim (a : Sq G) := Module.finrank ℂ (LinearMap.ker a.mulVecLin)
  have ex : ∃ n : ℕ, ∃ a : Sq G, a.PosSemidef ∧ a ≠ 0 ∧ T a = a ∧ dim a = n := by
    obtain ⟨a,p,b,c⟩ := stationary T pos tp
    exact ⟨_,a,p,b,c,rfl⟩
  obtain ⟨a,pa,na,ta,da⟩ := Nat.find_spec ex
  refine ⟨a,pa,na,ta,fun b pb tb => ?_⟩
  have nz : a + b ≠ 0 := fun e => na
    ((add_eq_zero_iff_of_nonneg pa.nonneg pb.nonneg).mp e).1
  have le : dim a ≤ dim (a+b) := da ▸ Nat.find_min' ex
    ⟨a+b,pa.add pb,nz,by rw [map_add,ta,tb],rfl⟩
  have h := le_inf_iff.mp (kerAdd pa pb)
  exact (Submodule.eq_of_le_of_finrank_le h.1 le) ▸ h.2

theorem supportOnto {ρ H : Sq G} (pr : ρ.PosSemidef) (ph : H.PosDef)
    (le : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker (H * ρ * H).mulVecLin) :
    LinearMap.range (H * ρ).mulVecLin = LinearMap.range ρ.mulVecLin ∧ ∃ D : Sq G, H * ρ * D = ρ := by
  have phh := ph.isHermitian
  have he : (H * ρ * H).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, phh.eq, pr.isHermitian.eq, Matrix.mul_assoc]
  have rk : (H * ρ * H).rank = ρ.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det H).mp ph.isUnit),
        rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det H).mp ph.isUnit)]
  have de := (H * ρ * H).mulVecLin.finrank_range_add_finrank_ker
  have dr := ρ.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank at rk
  have ke := Submodule.eq_of_le_of_finrank_le le (by omega)
  obtain ⟨D,hd⟩ := rightFactor he pr.isHermitian ke.ge
  rw [Matrix.mul_assoc (H * ρ)] at hd
  refine ⟨?_, H * D,hd⟩
  have sub : LinearMap.range ρ.mulVecLin ≤ LinearMap.range (H * ρ).mulVecLin := by
    conv_lhs => rw [← hd,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  exact (Submodule.eq_of_le_of_finrank_le sub
    (rank_mul_eq_right_of_isUnit_det H ρ ((isUnit_iff_isUnit_det H).mp ph.isUnit)).le).symm

end CatSepAnchor
