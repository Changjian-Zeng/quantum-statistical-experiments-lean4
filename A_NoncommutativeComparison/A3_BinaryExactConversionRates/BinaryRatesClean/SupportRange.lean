import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace CommonForms
open Filter Topology
set_option maxHeartbeats 1200000
variable {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)

abbrev Control := {f : A →ₗ[ℂ] ℂ // ∀ x ∈ S, ‖f x‖ ≤ 1}

def quiet : Control S :=
  ⟨0,fun _ _ => by simp⟩

def FiniteValue (x : A) : Prop :=
  ∃ C : ℝ, ∀ f : Control S, ‖f.val x‖ ≤ C

def heightAt (x : A) : ℝ := ⨆ f : Control S, ‖f.val x‖

theorem finite_mem {x : A} (h : x ∈ S) : FiniteValue S x :=
  ⟨1,fun f => f.property x h⟩

theorem finite_add {x y : A} (h : FiniteValue S x) (k : FiniteValue S y) :
    FiniteValue S (x+y) := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := k
  exact ⟨a+c,fun f => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (b f) (d f))⟩

theorem finite_scale (a : ℂ) {x : A} (h : FiniteValue S x) : FiniteValue S (a • x) := by
  obtain ⟨C,p⟩ := h
  refine ⟨‖a‖*C,fun f => ?_⟩
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (p f) (norm_nonneg _)

theorem le_height {x : A} (h : FiniteValue S x) (f : Control S) :
    ‖f.val x‖ ≤ heightAt S x := by
  obtain ⟨C,q⟩ := h
  exact le_ciSup (f:=fun u : Control S => ‖u.val x‖)
    ⟨C,Set.forall_mem_range.mpr q⟩ f

theorem height_nonneg {x : A} (h : FiniteValue S x) : 0 ≤ heightAt S x :=
  (norm_nonneg _).trans (le_height S h (quiet S))

theorem height_le {x : A} {C : ℝ} (h : ∀ f : Control S, ‖f.val x‖ ≤ C) : heightAt S x ≤ C := by
  have : Nonempty (Control S) := ⟨quiet S⟩
  exact ciSup_le h

theorem height_scale (a : ℂ) {x : A} (h : FiniteValue S x) :
    heightAt S (a • x) ≤ ‖a‖ * heightAt S x := by
  refine height_le S fun f => ?_
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (le_height S h f) (norm_nonneg _)

end CommonForms
#print axioms CommonForms.Control
#print axioms CommonForms.quiet
#print axioms CommonForms.FiniteValue
#print axioms CommonForms.heightAt
#print axioms CommonForms.finite_mem
#print axioms CommonForms.finite_add
#print axioms CommonForms.finite_scale
#print axioms CommonForms.le_height
#print axioms CommonForms.height_nonneg
#print axioms CommonForms.height_le
#print axioms CommonForms.height_scale
