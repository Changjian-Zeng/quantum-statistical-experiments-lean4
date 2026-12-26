import SymmetricReturn.Broad
import SymmetricReturn.SampleFinite
import SymmetricReturn.Reflection
import SymmetricReturn.Implementation

noncomputable section
namespace SymmetricReturn
open Real AuxiliaryRadius LatticeReturn QuantumCommon Filter Topology FlagCriteria.Radius
open Matrix BlockDiagMemory
open scoped Kronecker

theorem finite_comparison {u v B : ℝ} (hu : 0 < u) (hv : u < v) (hb : 0 < B) :
    ∃ (m : ℕ) (A : ℝ) (P : Profile m), 0 < A ∧ (∀ i, 0 < P.p i) ∧
      P.bound A ∧ P.strict u v B := by
  obtain ⟨K,hK,hout⟩ := beyond hu hv hb
  obtain ⟨w,_,ht⟩ := broad hu hv hb
  obtain ⟨A,ha,hwindow⟩ := ht K hK
  have hr := add_pos_of_pos_of_nonneg ha hK
  let f := fun (x y : ℝ) => difference u v B (x-y) * curve w y
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f difference curve
    fun_prop
  obtain ⟨m,p,y,hp,hy,hg⟩ := sample_negative ha hr f hf hwindow
  obtain ⟨P,h₁,h₂,h₃⟩ := extend_sum hp hy (w:=w) hr hout hg
  exact ⟨m+m,A,P,ha,h₁,h₂,h₃⟩

variable {C D : Step} {J : ℝ}

theorem finite_return (h : Contact C D J) (hj : 0 < J) (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (A : ℝ) (P : Profile m), 0 < A ∧ (∀ i, 0 < P.p i) ∧
      P.bound A ∧ P.strict (C.variance 0) (D.variance 0) ((d:ℝ)*J) ∧
      classicalUpper C.diagonal D.diagonal d A ∧
      (∀ᶠ n : ℕ in atTop, available C.diagonal D.diagonal d n (P.aux n) ∧
        information (P.aux n) ≤ A*√(n:ℝ)/2+1/2) ∧
      ∀ {U : Type} [Fintype U] [DecidableEq U]
        (T : Fin 2 → Matrix U U ℂ), (∀ i, IsQuantumState (T i)) →
        ∀ᶠ n : ℕ in atTop, available (fun i => C.diagonal i ⊗ₖ T i)
          (fun i => D.diagonal i ⊗ₖ T i) d n (P.aux n) := by
  obtain ⟨m,A,P,ha,hp,hb,cmp⟩ := finite_comparison (C.variance_pos 0) h.spread
    (mul_pos (Nat.cast_pos.mpr hd) hj)
  refine ⟨m,A,P,ha,hp,hb,cmp,P.upper h hp hb cmp,?_,fun T ht => P.common h cmp T ht⟩
  filter_upwards [P.implement h cmp] with n hn
  exact ⟨hn,P.reading_le (fun i _ => hb i) n⟩

end SymmetricReturn
