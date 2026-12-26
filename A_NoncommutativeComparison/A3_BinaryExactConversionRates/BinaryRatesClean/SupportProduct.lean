import SupportRange
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
noncomputable section
namespace CommonForms
open Filter Topology
set_option maxHeartbeats 1200000
variable {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)


theorem height_product_bound {x y : A} (hx : FiniteValue S x) (hy : FiniteValue S y)
    (f : Control S) {b : ℝ} (h : heightAt S x < b) :
    ‖f.val (x*y)‖ ≤ b * heightAt S y := by
  have bp := (height_nonneg S hx).trans_lt h
  let g : A →ₗ[ℂ] ℂ := (b:ℂ)⁻¹ • (f.val.comp (LinearMap.mulLeft ℂ x))
  have eq (v : A) : ‖g v‖ = ‖f.val (x*v)‖ / b := by
    change ‖(b:ℂ)⁻¹ • f.val (x*v)‖ = _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg bp.le,div_eq_inv_mul]
  have d (u : A) (hu : u ∈ S) : ‖g u‖ ≤ 1 := by
    let v : Control S := ⟨f.val.comp (LinearMap.mulRight ℂ u),
      fun z hz => f.property _ (S.mul_mem hz hu)⟩
    rw [eq,div_le_iff₀ bp,one_mul]
    exact (le_height S hx v).trans h.le
  have p : ‖g y‖ ≤ heightAt S y := le_height S hy ⟨g,d⟩
  rwa [eq,div_le_iff₀' bp] at p

theorem height_product {x y : A} (hx : FiniteValue S x) (hy : FiniteValue S y)
    (f : Control S) : ‖f.val (x*y)‖ ≤ heightAt S x * heightAt S y := by
  have ht : Tendsto (fun b : ℝ => b * heightAt S y) (𝓝[>] (heightAt S x))
      (𝓝 (heightAt S x * heightAt S y)) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ h =>
    height_product_bound S hx hy f h)

def carrierAlg : Subalgebra ℂ A where
  carrier := {x | FiniteValue S x}
  one_mem' := finite_mem S S.one_mem
  zero_mem' := ⟨0,by intro f; simp⟩
  mul_mem' := fun hx hy => ⟨_,height_product S hx hy⟩
  add_mem' := fun hx hy => finite_add S hx hy
  algebraMap_mem' a := by
    change FiniteValue S _
    rw [Algebra.algebraMap_eq_smul_one]
    exact finite_scale S a (finite_mem S S.one_mem)

def carrierNorm : RingSeminorm (carrierAlg S) where
  toFun x := heightAt S x.val
  map_zero' := by
    apply le_antisymm (height_le S (by intro f; simp))
    exact height_nonneg S (carrierAlg S).zero_mem
  add_le' x y := by
    refine height_le S fun f => ?_
    rw [Subalgebra.coe_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_height S x.property f) (le_height S y.property f))
  neg' x := by simp [heightAt]
  mul_le' x y := height_le S (height_product S x.property y.property)

end CommonForms
#print axioms CommonForms.height_product_bound
#print axioms CommonForms.height_product
#print axioms CommonForms.carrierAlg
#print axioms CommonForms.carrierNorm
