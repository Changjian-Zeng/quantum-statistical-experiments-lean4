import QuantumSpectral.FiberTypes
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.LinearCombination

noncomputable section
open WeakDual Filter
open scoped Classical Topology
namespace QuantumSpectral.Interpolation
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem two_bezout (u v : A)
    (h : ∀ φ : characterSpace ℂ A, φ u = 0 → φ v ≠ 0) :
    ∃ a b : A, a * u + b * v = 1 := by
  apply Ideal.mem_span_pair.mp
  by_contra bad
  let J : Ideal A := Ideal.span {u,v}
  have ht : J ≠ ⊤ := fun eq => bad ((Ideal.eq_top_iff_one J).mp eq)
  obtain ⟨M,hM,hm⟩ := J.exists_le_maximal ht
  apply h M.toCharacterSpace
  · exact M.toCharacterSpace_apply_eq_zero_of_mem (hm (Ideal.subset_span (by simp)))
  · exact M.toCharacterSpace_apply_eq_zero_of_mem (hm (Ideal.subset_span (by simp)))

def pivot (x : A) (z : ℂ) := algebraMap ℂ A z - x

omit [CompleteSpace A] in
theorem pivot_diff (x : A) (z : ℂ) : DifferentiableAt ℂ (pivot x) z := by
  have h : (algebraMap ℂ A : ℂ → A) = fun t : ℂ => t • (1 : A) :=
    funext fun t => by rw [Algebra.smul_def,mul_one]
  unfold pivot
  rw [h]
  exact (differentiableAt_id.smul_const _).sub_const _

def Germ (x : A) (z : ℂ) (f b : ℂ → A) : Prop :=
  ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w ∧ DifferentiableAt ℂ b w ∧
    f w*f w - f w = pivot x w * b w

theorem divide_germs {x : A} {z : ℂ} {f g b c : ℂ → A}
    (hf : Germ x z f b) (hg : Germ x z g c)
    (he : ∀ φ : characterSpace ℂ A, φ x = z → φ (f z) = φ (g z)) :
    ∃ D : ℂ → A, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ D w ∧
      f w - g w = pivot x w * D w := by
  have hb := hf.self_of_nhds
  obtain ⟨p,q,hpq⟩ := two_bezout (pivot x z) (f z + g z - 1) (by
    intro φ hv
    simp only [pivot,map_sub,AlgHomClass.commutes,sub_eq_zero] at hv
    have hh := congrArg (fun a => φ a) hb.2.2
    simp only [pivot,map_sub,map_mul,AlgHomClass.commutes,hv,sub_self,zero_mul] at hh
    simp only [map_sub,map_add,map_one,← he φ hv.symm]
    intro h
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    linear_combination (2 * φ (f z) - 1) * h - 4 * hh)
  let F := fun w => p * pivot x w + q * (f w + g w - 1)
  have df : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w := by
    filter_upwards [hf,hg] with w hw kw
    exact ((pivot_diff x w).const_mul p).add (((hw.1.add kw.1).sub_const 1).const_mul q)
  have hu : ∀ᶠ w in 𝓝 z, IsUnit (F w) := by
    have hh : F z = 1 := hpq
    exact df.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (F z) by rw [hh]; exact isUnit_one))
  refine ⟨fun w => (p*(f w - g w) + q*(b w - c w)) * Ring.inverse (F w), ?_⟩
  filter_upwards [hf,hg,df,hu] with w hw kw dw uw
  constructor
  · exact (((hw.1.sub kw.1).const_mul p).add ((hw.2.1.sub kw.2.1).const_mul q)).mul (dw.inverse uw)
  · calc
      f w - g w = (f w - g w) * (F w * Ring.inverse (F w)) := by rw [Ring.mul_inverse_cancel _ uw,mul_one]
      _ = _ := by
        have e : (f w - g w)*F w = pivot x w * (p*(f w-g w) + q*(b w-c w)) := by
          dsimp [F]
          linear_combination q * hw.2.2 - q * kw.2.2
        rw [← mul_assoc, e, mul_assoc (pivot x w)]
end QuantumSpectral.Interpolation
