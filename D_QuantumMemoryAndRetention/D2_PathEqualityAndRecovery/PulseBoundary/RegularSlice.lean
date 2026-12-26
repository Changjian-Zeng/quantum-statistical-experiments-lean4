import GibbsCommutant

noncomputable section
namespace LieMemory
open Matrix Module Topology
open scoped Matrix.Norms.L2Operator

theorem pencil_exception {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (C : End ℝ E) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s, ∀ x : E, x + t • C x = 0 → x = 0 := by
  refine ⟨(fun a : ℝ => -a⁻¹) '' {a | C.HasEigenvalue a},C.finite_hasEigenvalue.image _,?_⟩
  intro t ht x e
  by_contra hx
  have nz : t ≠ 0 := by
    rintro rfl
    simp [hx] at e
  have ev : C.HasEigenvalue (-t⁻¹) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
    have h : t • C x = -x := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
    rw [neg_smul,← smul_neg,← h,inv_smul_smul₀ nz]
  exact ht ⟨_,ev,by simp⟩

theorem finite_rank_loss {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] [FiniteDimensional ℝ F] (f g : E →ₗ[ℝ] F) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s,
      finrank ℝ (LinearMap.range f) ≤ finrank ℝ (LinearMap.range (f + t • g)) := by
  obtain ⟨A,hA⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  obtain ⟨B,hB⟩ := LinearMap.exists_leftInverse_of_injective f.range.subtype
    f.range.ker_subtype
  let C := B.comp (g.comp A)
  obtain ⟨s,hs,good⟩ := pencil_exception C
  refine ⟨s,hs,fun t ht => ?_⟩
  have inj : Function.Injective ((f+t • g).comp A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have e : f (A x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hA x)
    have b : B x.val = x := LinearMap.congr_fun hB x
    have eq := congrArg B hx
    rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,map_zero,e,b] at eq
    exact good t ht x eq
  exact (LinearMap.finrank_range_of_inj inj).symm.trans_le
    (Submodule.finrank_mono (LinearMap.range_comp_le_range A _))

variable {d : ℕ} {W : Submodule ℝ (Space d)} {H : Space d}

theorem line_rank_loss (W : Submodule ℝ (Space d)) (L D : Space d) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s, degree W L ≤ degree W (L + t • D) := by
  let f := (action L).domRestrict W
  let g := (action D).domRestrict W
  obtain ⟨s,hs,r⟩ := finite_rank_loss f g
  refine ⟨s,hs,fun t ht => ?_⟩
  have e : f + t • g = (action (L + t • D)).domRestrict W := by
    apply LinearMap.ext
    intro x
    change action L x.val + t • action D x.val = action (L + t • D) x.val
    rw [swap_action L,swap_action D,swap_action (L + t • D),map_add,map_smul,
      smul_neg,neg_add]
  have le := r t ht
  rw [e,LinearMap.range_domRestrict,LinearMap.range_domRestrict] at le
  exact le

theorem regular_in_open (H : Space d) (U : Set W) (op : IsOpen U) (ne : U.Nonempty)
    (z : W) : ∃ w ∈ U, degree W (H + z.val) ≤ degree W (H + w.val) := by
  obtain ⟨u,hu⟩ := ne
  let path : ℝ → W := fun t => z + t • (u-z)
  have cont : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have mem : path 1 ∈ U := by simpa [path] using hu
  have inf : (path ⁻¹' U).Infinite :=
    infinite_of_mem_nhds (1 : ℝ) ((op.preimage cont).mem_nhds mem)
  obtain ⟨s,hs,bd⟩ := line_rank_loss W (H+z.val) (u.val-z.val)
  obtain ⟨t,ht,out⟩ := inf.exists_notMem_finite hs
  refine ⟨path t,ht,?_⟩
  have e : H + (path t).val = H + z.val + t • (u.val-z.val) := (add_assoc _ _ _).symm
  rw [e]
  exact bd t out

end LieMemory
