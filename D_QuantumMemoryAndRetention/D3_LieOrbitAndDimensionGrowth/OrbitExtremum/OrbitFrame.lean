import OrbitFilter
import TraceCenter

noncomputable section
namespace LieMemory
open Matrix Module
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {V : Submodule ℝ (Space d)} {H Y : Space d}

theorem stable_degree (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (stable : ∀ M ∈ V, action H M ∈ V) : degree V H ≤ peak V := by
  obtain ⟨Z,hz,orth⟩ := trace_split hh H
  have st : ∀ M ∈ V, action (H-Z) M ∈ V := by
    intro M hm
    rw [action_sub_left]
    exact V.sub_mem (stable M hm) (cl Z hz M hm)
  have central := central_of_orthogonal hh cl st orth
  have sub : orbit V H ≤ orbit V Z := by
    rintro _ ⟨M,hm,rfl⟩
    refine ⟨M,hm,?_⟩
    have eq : action (H-Z) M = 0 := by
      change Complex.I • ((H-Z)*M - M*(H-Z)) = 0
      rw [central M hm,sub_self,smul_zero]
    rw [action_sub_left] at eq
    exact (sub_eq_zero.mp eq).symm
  exact (Submodule.finrank_mono sub).trans (degree_le hz)

def edgeFrame (U : Space d) : Space d →ₗ[ℝ] Space d where
  toFun M := Uᴴ * M * U
  map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem edgeFrame_action (U : Space d) (hu : Uᴴ * U = 1) (A B : Space d) :
    edgeFrame U (action A B) = action (edgeFrame U A) (edgeFrame U B) := by
  have h (X Y : Space d) : Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ * X) U Uᴴ,
      mul_eq_one_comm.mp hu,Matrix.mul_one,Matrix.mul_assoc Uᴴ X Y]
  change Uᴴ * (Complex.I • (A*B - B*A)) * U =
    Complex.I • (Uᴴ * A * U * (Uᴴ * B * U) - Uᴴ * B * U * (Uᴴ * A * U))
  rw [h,h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

theorem frame_peak (s : Fin d → ℝ) (U : Space d) (hu : Uᴴ * U = 1)
    (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (stable : ∀ M ∈ V, action H M ∈ V) (hy : Y ∈ V)
    (diag : Uᴴ * H * U = edgeAxis s)
    (hne : ∀ e : Edge d, edgeGap s e ≠ 0)
    (hinj : Function.Injective (fun e : Edge d => (edgeGap s e)^2))
    (hall : ∀ e : Edge d, (Uᴴ * Y * U) e.val.1 e.val.2 ≠ 0) :
    d*(d-1) ≤ peak V := by
  let W := (orbit V H).map (edgeFrame U)
  have eq : edgeFrame U H = edgeAxis s := diag
  have st : ∀ M ∈ W, action (edgeAxis s) M ∈ W := by
    rintro _ ⟨_,⟨M,hm,rfl⟩,rfl⟩
    refine ⟨_,⟨_,stable M hm,rfl⟩,?_⟩
    rw [edgeFrame_action U hu,eq]
  have hY : action (edgeAxis s) (edgeFrame U Y) ∈ W := by
    refine ⟨_,⟨Y,hy,rfl⟩,?_⟩
    rw [edgeFrame_action U hu,eq]
  have all (e : Edge d) : action (edgeAxis s) (edgeFrame U Y) e.val.1 e.val.2 ≠ 0 := by
    rw [edge_action_entry]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hne e))) (hall e)
  have sur := edge_surjective s st hY hne hinj all
  rw [← edge_dim d]
  exact (LinearMap.finrank_le_finrank_of_surjective sur).trans
    ((Submodule.finrank_map_le _ _).trans (stable_degree hh cl stable))

end LieMemory
