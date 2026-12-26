import AtomPair

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms

set_option maxHeartbeats 1250000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem atom_cross (i j k l : D) :
    symAct (Matrix.single i j (1 : ℂ) + Matrix.single k l 1) 2 -
      symAct (Matrix.single i j (1 : ℂ)) 2 - symAct (Matrix.single k l (1 : ℂ)) 2 =
    symAct (Matrix.single i l (1 : ℂ) + Matrix.single k j 1) 2 -
      symAct (Matrix.single i l (1 : ℂ)) 2 - symAct (Matrix.single k j (1 : ℂ)) 2 := by
  have entry (a b x y : D) : Matrix.single a b (1 : ℂ) x y =
      (if x = a then (1 : ℂ) else 0) * (if y = b then (1 : ℂ) else 0) := by
    rw [Matrix.single_apply]
    split_ifs <;> norm_num <;> grind
  let T (a b : D) := tensorPowerMat (Matrix.single i a (1 : ℂ) + Matrix.single k b 1) 2 -
    tensorPowerMat (Matrix.single i a (1 : ℂ)) 2 - tensorPowerMat (Matrix.single k b (1 : ℂ)) 2
  have swap : T j l * symColumn D 2 = T l j * symColumn D 2 := by
    ext x t : 1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let e := Equiv.arrowCongr σ.symm (Equiv.refl D)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    rw [show e y = y ∘ σ from rfl, sym_perm]
    refine congrArg (· * symColumn D 2 y t) ?_
    simp only [T, Matrix.sub_apply, tensorPowerMat_apply, Fin.prod_univ_two, Matrix.add_apply,
      Function.comp_apply, show σ 0 = 1 from Equiv.swap_apply_left _ _,
      show σ 1 = 0 from Equiv.swap_apply_right _ _, entry]
    ring
  simpa only [T, symAct_tensor, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    using congrArg (fun B => (symColumn D 2)ᴴ * B) swap

theorem atom_minor (f : Sq D →ₗ[ℂ] ℂ)
    (p : ∃ g : Sq ↥(typeSet D 2) →ₗ[ℂ] ℂ, ∀ A, g (symAct A 2) = (f A) ^ 2) :
    ∀ i j k l, f (Matrix.single i j 1) * f (Matrix.single k l 1) =
      f (Matrix.single i l 1) * f (Matrix.single k j 1) := by
  obtain ⟨g, hg⟩ := p
  intro i j k l
  have e := congrArg g (atom_cross i j k l)
  simp only [map_sub, hg, map_add] at e
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  linear_combination e

theorem atom_pair_of_square (f : Sq D →ₗ[ℂ] ℂ) (hf : f 1 ≠ 0)
    (p : ∃ g : Sq ↥(typeSet D 2) →ₗ[ℂ] ℂ, ∀ A, g (symAct A 2) = (f A) ^ 2) :
    ∃ u v : D → ℂ, star u ⬝ᵥ v = f 1 ∧ ∀ A, f A = star u ⬝ᵥ (A *ᵥ v) :=
  atom_pair f hf (atom_minor f p)

end NearForms

#print axioms NearForms.atom_cross
#print axioms NearForms.atom_minor
#print axioms NearForms.atom_pair_of_square
