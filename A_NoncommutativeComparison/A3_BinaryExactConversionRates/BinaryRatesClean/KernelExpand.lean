import FiniteSymbol

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} {K L : (D → ℂ) → Poly D}

theorem expand_scalar {c : (D → ℂ) → ℂ} (a : Continuous c) :
    Expandable (fun z => C (c z)) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => 1, fun _ => a, ?_⟩
  intro z
  simp

theorem Expandable.mul (a : Expandable K) (b : Expandable L) :
    Expandable (fun z => K z * L z) := by
  obtain ⟨I, _, c, V, h, e⟩ := a
  obtain ⟨J, _, d, W, k, f⟩ := b
  refine ⟨I × J, inferInstance, fun t z => c t.1 z * d t.2 z, fun t => V t.1 * W t.2,
    fun t => (h t.1).mul (k t.2), ?_⟩
  intro z
  dsimp only
  rw [e, f, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem Expandable.conj (a : Expandable K) : Expandable (fun z => conjPoly (K z)) := by
  obtain ⟨I, _, c, V, h, e⟩ := a
  refine ⟨I, inferInstance, fun i z => star (c i z), fun i => conjPoly (V i),
    fun i => (h i).star, ?_⟩
  intro z
  simp only [e, map_sum, map_mul, conjPoly_C]

theorem Expandable.pow (a : Expandable K) (n : ℕ) :
    Expandable (fun z => K z ^ n) := by
  induction n with
  | zero =>
    simpa only [map_one, pow_zero] using
      (expand_scalar (D := D) (c := fun _ => 1) continuous_const)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul a

variable [Fintype D]

theorem expand_linear : Expandable (linearPoly (D := D)) :=
  ⟨D, inferInstance, fun i z => star (z i), fun i => X (Sum.inl i),
    fun i => (continuous_apply i).star, fun _ => rfl⟩

theorem kernel_expand {g : (D → ℂ) → ℝ} (c : Continuous g) (n : ℕ) :
    Expandable (fun z => KernelSymbol g n z) :=
  (expand_scalar (Complex.continuous_ofReal.comp c)).mul
    ((expand_linear.mul expand_linear.conj).pow n)

end SphereCalculus

#print axioms SphereCalculus.expand_scalar
#print axioms SphereCalculus.Expandable.mul
#print axioms SphereCalculus.Expandable.conj
#print axioms SphereCalculus.Expandable.pow
#print axioms SphereCalculus.expand_linear
#print axioms SphereCalculus.kernel_expand
