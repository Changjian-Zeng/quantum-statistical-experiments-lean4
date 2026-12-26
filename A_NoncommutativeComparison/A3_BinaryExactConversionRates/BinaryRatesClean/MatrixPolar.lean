import MatrixAtom

noncomputable section
namespace CommonForms
open Matrix QCert JointGrid CongruentForms RayForms NearForms

set_option maxHeartbeats 950000

variable {D : Type}

theorem effect_outer (S : Submodule ℂ (Sq D))
    (h : ∀ x : D → ℂ, RayForms.effect x ∈ S) (x y : D → ℂ) :
    vecMulVec x (star y) ∈ S := by
  have e : (4 : ℂ)⁻¹ • (RayForms.effect (x + y) - RayForms.effect (x - y) +
      Complex.I • (RayForms.effect (x + Complex.I • y) -
        RayForms.effect (x - Complex.I • y))) = vecMulVec x (star y) := by
    ext i j : 1
    have hi : star Complex.I = -Complex.I := by simp
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, RayForms.effect,
      vecMulVec_apply, Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_sub, star_mul, hi]
    linear_combination ((y i * star (x j) - x i * star (y j)) / 2) * Complex.I_sq
  rw [← e]
  exact S.smul_mem _ (S.add_mem (S.sub_mem (h _) (h _))
    (S.smul_mem _ (S.sub_mem (h _) (h _))))

variable [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem effect_single (S : Submodule ℂ (Sq D))
    (h : ∀ x : D → ℂ, RayForms.effect x ∈ S) (i j : D) :
    Matrix.single i j (1 : ℂ) ∈ S := by
  let e (i x : D) : ℂ := if x = i then 1 else 0
  have eq : Matrix.single i j (1 : ℂ) = vecMulVec (e i) (star (e j)) := by
    ext x y : 1
    rw [Matrix.single_apply, vecMulVec_apply, Pi.star_apply]
    unfold e
    split_ifs <;> norm_num <;> grind
  rw [eq]
  exact effect_outer S h _ _

theorem effect_span (S : Submodule ℂ (Sq D))
    (h : ∀ x : D → ℂ, RayForms.effect x ∈ S) (A : Sq D) : A ∈ S := by
  have e : (∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ)) = A := by
    ext i j : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    S.smul_mem _ (effect_single S h i j)

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem atom_span (_h : Ordinary c g) (X Y : Packet L) [Nonempty Y.D] (n : ℕ)
    (A : Sq ↥(typeSet X.D n)) :
    A ∈ Submodule.span ℂ (Set.range (fun v : Atom c X Y n => v.gram)) := by
  refine effect_span _ (fun x => Submodule.subset_span ?_) A
  exact atom_effect c X Y n x

end CommonForms

#print axioms CommonForms.effect_outer
#print axioms CommonForms.effect_single
#print axioms CommonForms.effect_span
#print axioms CommonForms.atom_span
