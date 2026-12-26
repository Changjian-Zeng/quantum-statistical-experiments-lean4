import TypeMass
import RayBase

noncomputable section
namespace RayForms
open CongruentForms Real
set_option maxHeartbeats 650000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem pure_coord_sq (x : D → ℂ) (t : ↥(typeSet D n)) :
    ‖pureCoord n x t‖^2 = (multiplicity n t.val : ℝ) * ∏ i, (‖x i‖^2)^t.val i := by
  rw [pureCoord,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    norm_prod,← Finset.prod_pow]
  exact congrArg ((multiplicity n t.val : ℝ) * ·) (Finset.prod_congr rfl fun i _ => by
    rw [norm_pow,← pow_mul,mul_comm, pow_mul])

theorem empirical_mass (t : ↥(typeSet D n)) (hn : 0 < n) :
    1 ≤ ((n:ℝ)+1)^Fintype.card D *
      ((multiplicity n t.val : ℝ) * ∏ i, ((t.val i:ℝ) / n)^t.val i) := by
  have eq : (∏ i, (n:ℝ)^t.val i) = (n:ℝ)^n := by
    rw [Finset.prod_pow_eq_pow_sum,type_sum t.property]
  simp only [div_pow, Finset.prod_div_distrib, eq, ← mul_div_assoc]
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^n), one_mul]
  exact_mod_cast type_mass t

theorem type_maximum [Nonempty D] (n : ℕ) (t : ↥(typeSet D n)) :
    ∃ x : D → ℂ, (∑ i, ‖x i‖^2) = 1 ∧
      1 ≤ ((n:ℝ)+1)^Fintype.card D * ‖pureCoord n x t‖^2 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · let a := Classical.arbitrary D
    let x : D → ℂ := fun i => if i = a then 1 else 0
    have empty (i : D) : t.val i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := t.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
        (type_sum t.property))
    refine ⟨x,?_,?_⟩
    · rw [Finset.sum_eq_single a]
      · simp [x]
      · intro i _ hi
        simp [x,hi]
      · simp
    rw [pure_coord_sq]
    simp only [empty,pow_zero,Finset.prod_const_one,mul_one,Nat.cast_zero,zero_add,one_pow,one_mul]
    exact_mod_cast multiplicity_pos t.property
  let p (i : D) := (t.val i:ℝ) / n
  let x (i : D) : ℂ := Real.sqrt (p i)
  have eq (i : D) : ‖x i‖^2 = p i := by
    have hp : 0 ≤ p i := by unfold p; positivity
    rw [show x i = (Real.sqrt (p i) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp]
  refine ⟨x,?_,?_⟩
  · simp only [eq,p,← Finset.sum_div,← Nat.cast_sum,type_sum t.property]
    exact div_self (by positivity)
  · rw [pure_coord_sq]
    simp only [eq]
    exact empirical_mass t hn

end RayForms
#print axioms RayForms.pure_coord_sq
#print axioms RayForms.empirical_mass
#print axioms RayForms.type_maximum
