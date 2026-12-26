import HolomorphicBase
import BiCoordinate
import BiLap

noncomputable section
namespace SphereCalculus
open MvPolynomial SphereMoments

variable {D : Type}

theorem field_as_sum (f : Poly D) :
    field f = ∑ s ∈ f.support, field (monomial s (f.coeff s)) := by
  apply ContinuousMap.ext
  intro z
  rw [ContinuousMap.sum_apply]
  change ev z f = ∑ s ∈ f.support, ev z (monomial s (f.coeff s))
  rw [← map_sum, ← MvPolynomial.as_sum f]

variable [Fintype D] [DecidableEq D]

theorem bi_grade {m n : ℕ} {f : Poly D} (x : D → ℂ) (h : BiOrder (n+m) n f) :
    field f ∈ wordGrades x m n := by
  rw [field_as_sum]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨a,b⟩ := bi_support.mp h s hs
  cases n with
  | zero => exact holo_mono x _ a b
  | succ n =>
    obtain ⟨i,j,c,e⟩ := bi_coord (f.coeff s) a b
    rw [e]
    exact monomial_mem x m (Nat.succ_pos n) i j c

theorem flat_grade {m n : ℕ} {f : Poly D} (x : D → ℂ) (h : BiOrder ((n+1)+m) (n+1) f) :
    field (flatLap f) ∈ wordGrades x m n := by
  rw [show n + 1 + m = n + m + 1 by omega] at h
  exact bi_grade x (flat_order h)

end SphereCalculus

#print axioms SphereCalculus.field_as_sum
#print axioms SphereCalculus.bi_grade
#print axioms SphereCalculus.flat_grade
