import TraceProjection
import StableExp
import CircleAlgebra

noncomputable section
namespace LieMemory
open Matrix Module MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {V : Submodule ℝ (Space d)}
  {W G H : BoundaryCircle → Space d} {a b : ℝ}

theorem projected_hermitian (Q : Space d →ₗ[ℂ] Space d)
    (hq : ∀ A, Q Aᴴ = (Q A)ᴴ)
    {U R X Y : Space d} (hr : R * U = 1)
    (hw : U * Uᴴ = exp X)
    (hc : ∀ Z, Q (exp X * Z * (exp X)⁻¹) = exp X * Q Z * (exp X)⁻¹)
    (hy : Y.IsHermitian) :
    (R * Q (U * Y * R) * U).IsHermitian := by
  let M := U * Y * R
  have ha : exp X * Rᴴ = U := by
    rw [← hw,Matrix.mul_assoc,← conjTranspose_mul,hr,conjTranspose_one,Matrix.mul_one]
  have hb : R * exp X = Uᴴ := by
    rw [← hw,← Matrix.mul_assoc,hr,Matrix.one_mul]
  have hi : exp X * (exp X)⁻¹ = 1 := by rw [← Matrix.exp_neg,← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  have hi' : (exp X)⁻¹ * exp X = 1 := mul_eq_one_comm.mp hi
  have hd : Uᴴ * (exp X)⁻¹ = R := by
    rw [← hb,Matrix.mul_assoc,hi,Matrix.mul_one]
  have he : exp X * Mᴴ * (exp X)⁻¹ = M := by
    unfold M
    rw [conjTranspose_mul,conjTranspose_mul,hy.eq,← Matrix.mul_assoc,ha,
      Matrix.mul_assoc,Matrix.mul_assoc,hd,Matrix.mul_assoc]
  have h := hc Mᴴ
  rw [he,hq] at h
  change (R * Q M * U)ᴴ = R * Q M * U
  rw [conjTranspose_mul,conjTranspose_mul]
  calc
    _ = R * (exp X * (Q M)ᴴ * (exp X)⁻¹) * U := by
      have hg : (exp X)⁻¹ * U = Rᴴ := by
        rw [← ha,← Matrix.mul_assoc,hi',Matrix.one_mul]
      rw [← Matrix.mul_assoc R,← Matrix.mul_assoc R,hb,Matrix.mul_assoc _ (exp X)⁻¹,
        hg,Matrix.mul_assoc]
    _ = _ := by rw [← h]

theorem StripPair.action_mem (h : StripPair W G H a b)
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hw : ∀ᵐ t ∂circleLaw, ∃ X ∈ V, W t = exp X)
    {Y : Space d} (hy : Y ∈ V) :
    ∀ᵐ t ∂circleLaw, G t * Y * H t ∈ complexForm V := by
  obtain ⟨Q,hq,fix,adj,orth⟩ := trace_projection hh
  have hn : ∀ A ∈ complexForm V, (∀ B ∈ complexForm V, trace (A * B) = 0) → A = 0 :=
    fun _ ha => trace_nondegenerate hh ha
  have herm : ∀ᵐ t ∂circleLaw, (H t * Q (G t * Y * H t) * G t).IsHermitian := by
    filter_upwards [hw,h.boundary] with t ht hu
    obtain ⟨X,hx,he⟩ := ht
    exact projected_hermitian Q adj hu.2.1 (hu.2.2.trans he)
      (projection_exp_commute cl hx Q hn hq orth) (hh hy)
  filter_upwards [h.conjugated_constant Q Y herm,h.boundary] with t ht hu
  rw [fix Y (real_part_mem hy)] at ht
  have eq : G t * Y * H t = Q (G t * Y * H t) := by
    calc
      _ = G t * (H t * Q (G t * Y * H t) * G t) * H t := by rw [ht]
      _ = _ := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.1,Matrix.one_mul,
          Matrix.mul_assoc,hu.1,Matrix.mul_one]
  rw [eq]
  exact hq _

theorem StripPair.action_all (h : StripPair W G H a b)
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hw : ∀ᵐ t ∂circleLaw, ∃ X ∈ V, W t = exp X) :
    ∀ᵐ t ∂circleLaw, ∀ Y ∈ V, G t * Y * H t ∈ complexForm V := by
  let e := Module.finBasis ℝ V
  have he := ae_all_iff.mpr fun i => h.action_mem hh cl hw (e i).property
  filter_upwards [he] with t ht
  intro Y hy
  have hy' : ∑ i, (e.repr ⟨Y,hy⟩ i) • (e i).val = Y := by
    have heq := congrArg V.subtype (e.sum_repr ⟨Y,hy⟩)
    rw [map_sum] at heq
    simp only [map_smul] at heq
    exact heq
  rw [← hy']
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine (complexForm V).sum_mem fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact (complexForm V).smul_of_tower_mem _ (ht i)

theorem reverse_action {U R : Space d} (hr : R * U = 1)
    (h : ∀ X ∈ V, U * X * R ∈ complexForm V) :
    ∀ Y ∈ V, R * Y * U ∈ complexForm V := by
  let C := complexForm V
  have he (A : Space d) (ha : A ∈ C) : U * A * R ∈ C := by
    obtain ⟨X,hx,Y,hy,rfl⟩ := split_parts ha
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact C.add_mem (h X hx) (C.smul_mem _ (h Y hy))
  let L : C →ₗ[ℂ] C :=
    { toFun := fun X => ⟨U * X.val * R,he _ X.property⟩
      map_add' := by
        intro X Z
        apply Subtype.ext
        change U * (X.val + Z.val) * R = U * X.val * R + U * Z.val * R
        rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro r X
        apply Subtype.ext
        change U * (r • X.val) * R = r • (U * X.val * R)
        rw [Matrix.mul_smul,Matrix.smul_mul] }
  have hk (X : C) : R * (L X).val * U = X.val := by
    change R * (U * X.val * R) * U = X.val
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,hr,Matrix.mul_one]
  have hi : Function.Injective L := by
    intro X Z hx
    apply Subtype.ext
    rw [← hk X,← hk Z,hx]
  intro Y hy
  obtain ⟨Z,hz⟩ := LinearMap.surjective_of_injective hi ⟨Y,real_part_mem hy⟩
  have e := hk Z
  rw [hz] at e
  rw [show R * Y * U = Z.val from e]
  exact Z.property

theorem StripPair.inverse_action_all (h : StripPair W G H a b)
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hw : ∀ᵐ t ∂circleLaw, ∃ X ∈ V, W t = exp X) :
    ∀ᵐ t ∂circleLaw, ∀ Y ∈ V, H t * Y * G t ∈ complexForm V := by
  filter_upwards [h.action_all hh cl hw,h.boundary] with t ht hu
  exact reverse_action hu.2.1 ht

end LieMemory
