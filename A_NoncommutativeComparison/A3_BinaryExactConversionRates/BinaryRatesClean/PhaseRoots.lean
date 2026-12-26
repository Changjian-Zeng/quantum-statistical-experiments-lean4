import PeakConclusion
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace RayForms
open Matrix QCert CongruentForms
set_option maxHeartbeats 1000000

variable {D : Type} {n : ℕ}

def phaseRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n+1 : ℕ) : ℂ))

theorem phase_primitive (n : ℕ) : IsPrimitiveRoot (phaseRoot n) (n+1) :=
  Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)

def phaseAt (i : Fin (n+1)) : ℂ := phaseRoot n ^ i.val

theorem phase_norm (i : Fin (n+1)) : ‖phaseAt i‖ = 1 := by
  rw [phaseAt,norm_pow,Complex.norm_eq_one_of_pow_eq_one
    (phase_primitive n).pow_eq_one (Nat.succ_ne_zero _),one_pow]

theorem phase_unit (i : Fin (n+1)) (k : ℕ) :
    phaseAt i ^ k * star (phaseAt i ^ k) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,phase_norm]
  simp

theorem phase_zero {k : ℕ} (hk : 0 < k) (le : k ≤ n) :
    ∑ i : Fin (n+1), phaseAt i ^ k = 0 := by
  have e (a : ℕ) : (phaseRoot n ^ a) ^ k = (phaseRoot n ^ k) ^ a := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp only [phaseAt,e]
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀
    (sub_ne_zero.mpr ((phase_primitive n).pow_ne_one_of_pos_of_lt hk.ne' (Nat.lt_succ_of_le le)))
  rw [geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,(phase_primitive n).pow_eq_one,
    one_pow,sub_self,zero_mul]

theorem phase_cross {a b : ℕ} (ha : a ≤ n) (lt : b < a) :
    ∑ i : Fin (n+1), phaseAt i ^ a * star (phaseAt i ^ b) = 0 := by
  have e (i : Fin (n+1)) : phaseAt i ^ a * star (phaseAt i ^ b) = phaseAt i ^ (a-b) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel lt.le,pow_add]
    rw [mul_assoc,phase_unit,mul_one]
  simp only [e]
  exact phase_zero (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans ha)

theorem phase_pair {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ i : Fin (n+1), phaseAt i ^ a * star (phaseAt i ^ b)) =
      if a = b then ((n+1 : ℕ) : ℂ) else 0 := by
  rcases lt_trichotomy a b with lt|eq|gt
  · have t := congrArg star (phase_cross hb lt)
    rw [ite_eq_right lt.ne]
    simpa only [star_sum,star_mul,star_star,star_zero] using t
  · subst b
    simp only [phase_unit]
    simp
  · rw [ite_eq_right gt.ne',phase_cross ha gt]

def phaseVector (x : D → ℂ) (z : D → Fin (n+1)) (i : D) := x i * phaseAt (z i)

theorem phaseVector_norm (x : D → ℂ) (z : D → Fin (n+1)) (i : D) :
    ‖phaseVector x z i‖ = ‖x i‖ := by rw [phaseVector,norm_mul,phase_norm,mul_one]

theorem phaseVector_sq (x : D → ℂ) (z : D → Fin (n+1)) (i : D) :
    Complex.normSq (phaseVector x z i) = Complex.normSq (x i) := by
  rw [Complex.normSq_eq_norm_sq,phaseVector_norm,Complex.normSq_eq_norm_sq]

variable [Fintype D] [DecidableEq D]

def phaseWord (z : D → Fin (n+1)) (t : ↥(typeSet D n)) : ℂ :=
  ∏ i, phaseAt (z i) ^ t.val i

theorem phase_orthogonal (t u : ↥(typeSet D n)) :
    (∑ z : D → Fin (n+1), phaseWord z t * star (phaseWord z u)) =
      if t = u then (Fintype.card (D → Fin (n+1)) : ℂ) else 0 := by
  have bound (v : ↥(typeSet D n)) (i : D) : v.val i ≤ n :=
    (Finset.single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq (type_sum v.property)
  simp only [phaseWord,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : D => Fin (n+1))
    (fun i j => phaseAt j ^ t.val i * star (phaseAt j ^ u.val i))]
  by_cases e : t = u
  · subst u
    simp only [phase_unit]
    simp
  · rw [ite_eq_right e]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp (show t.val ≠ u.val from fun h => e (Subtype.ext h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((phase_pair (bound t i) (bound u i)).trans (ite_eq_right ne))

end RayForms
#print axioms RayForms.phaseRoot
#print axioms RayForms.phase_primitive
#print axioms RayForms.phaseAt
#print axioms RayForms.phase_norm
#print axioms RayForms.phase_unit
#print axioms RayForms.phase_zero
#print axioms RayForms.phase_cross
#print axioms RayForms.phase_pair
#print axioms RayForms.phaseVector
#print axioms RayForms.phaseVector_norm
#print axioms RayForms.phaseVector_sq
#print axioms RayForms.phaseWord
#print axioms RayForms.phase_orthogonal
