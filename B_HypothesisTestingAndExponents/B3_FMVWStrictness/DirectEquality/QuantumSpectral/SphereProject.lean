import QuantumSpectral.OrbitFlat
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Trace

/-! Trace normalization for a scalar second moment on the span of its support. -/
namespace QuantumSpectral
open Matrix
open scoped ComplexOrder

theorem tight_trace {d : ℕ} {G : Set (Space d)} {W : Submodule ℂ (Space d)}
    (hGW : G ⊆ (W : Set (Space d))) (hG : ∀ g ∈ G, sq g = 1)
    {P : Mat (Fin d × Fin d)}
    (hP : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G))
    {c : ℝ} (hc : ∀ X Y : Space d, X ∈ W → Y ∈ W →
      star (flat X) ⬝ᵥ P *ᵥ flat Y = (c : ℂ) * (star (flat X) ⬝ᵥ flat Y)) :
    (Module.finrank ℂ W : ℝ) * c = 1 := by
  let V := W.map (flatLinear d).toLinearMap
  have mass : P.trace.re = 1 := by
    have cv : Convex ℝ {Q : Mat (Fin d × Fin d) | Q.trace.re = 1} := by
      intro A ha B hb a b _ _ he
      change (a • A + b • B).trace.re = 1
      rw [trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re,
        Complex.smul_re, smul_eq_mul, smul_eq_mul, show A.trace.re = 1 from ha,
        show B.trace.re = 1 from hb, mul_one, mul_one, he]
    apply convexHull_min _ cv hP
    rintro _ ⟨g,hg,rfl⟩
    change (vecMulVec (flat g) (star (flat g))).trace.re = 1
    rw [trace_vecMulVec, dotProduct_comm, flat_dot]
    exact hG g hg
  have mem : ∀ v, P *ᵥ v ∈ V := by
    have cv : Convex ℝ {Q : Mat (Fin d × Fin d) | ∀ v, Q *ᵥ v ∈ V} := by
      intro A ha B hb a b _ _ _ v
      rw [add_mulVec, smul_mulVec, smul_mulVec]
      exact V.add_mem (V.smul_of_tower_mem a (ha v)) (V.smul_of_tower_mem b (hb v))
    apply convexHull_min _ cv hP
    rintro _ ⟨g,hg,rfl⟩ v
    have h : flat g ∈ V := ⟨g,hGW hg,rfl⟩
    have e : vecMulVec (flat g) (star (flat g)) *ᵥ v =
        (star (flat g) ⬝ᵥ v) • flat g := by
      funext i
      rw [vecMulVec_mulVec]
      exact mul_comm _ _
    rw [e]
    exact V.smul_mem _ h
  have pair : ∀ u ∈ V, ∀ v ∈ V, star u ⬝ᵥ P *ᵥ v = (c : ℂ) * (star u ⬝ᵥ v) := by
    rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
    exact hc X Y hx hy
  let L := (Matrix.toLin' P).codRestrict V mem
  have act : L.comp V.subtype = (c : ℂ) • (LinearMap.id : V →ₗ[ℂ] V) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change P *ᵥ v.val = (c : ℂ) • v.val
    apply sub_eq_zero.mp
    apply dotProduct_star_self_eq_zero.mp
    have h := V.sub_mem (mem v.val) (V.smul_mem (c : ℂ) v.property)
    rw [dotProduct_sub, pair _ h _ v.property, dotProduct_smul, smul_eq_mul, sub_self]
  have tr : P.trace = (c : ℂ) * Module.finrank ℂ V := by
    rw [← Matrix.trace_toLin'_eq]
    change LinearMap.trace ℂ _ (V.subtype.comp L) = _
    rw [LinearMap.trace_comp_comm', act, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [tr, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm] at mass
  rw [← (flatLinear d).finrank_map_eq W]
  exact mass

end QuantumSpectral
