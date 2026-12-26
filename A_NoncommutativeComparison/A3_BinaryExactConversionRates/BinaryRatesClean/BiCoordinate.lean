import BiSupport
import WordGrades

noncomputable section
namespace SphereCalculus
open SphereMoments MvPolynomial CongruentForms RayForms

variable {D : Type} [Fintype D] [DecidableEq D]

def coordFactor {l : ℕ} (i : ↥(typeSet D l)) : ℂ :=
  (Real.sqrt (CongruentForms.multiplicity l i.val) : ℂ)

theorem coord_factor_ne {l : ℕ} (i : ↥(typeSet D l)) : coordFactor i ≠ 0 := by
  have p : 0 < (CongruentForms.multiplicity l i.val : ℝ) :=
    Nat.cast_pos.mpr (multiplicity_pos i.property)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'

theorem coord_as_power (m n : ℕ) (i : ↥(typeSet D (n+m))) (j : ↥(typeSet D n))
    (c : ℂ) (z : D → ℂ) :
    monomialPair m n i j c z =
      c * (coordFactor i * star (coordFactor j)) * powerPair i.val j.val z := by
  change c * (pureCoord (n+m) z i * star (pureCoord n z j)) = _
  rw [pureCoord, pureCoord, star_mul, coordFactor, coordFactor, powerPair]
  ring

theorem bi_coord {n m : ℕ} {s : D ⊕ D →₀ ℕ} (c : ℂ)
    (a : (∑ i, s (Sum.inl i)) = n+m) (b : (∑ i, s (Sum.inr i)) = n) :
    ∃ i j c', field (monomial s c) = monomialPair (D := D) m n i j c' := by
  obtain ⟨w,hw⟩ := power_word _ a
  obtain ⟨v,hv⟩ := power_word _ b
  let i : ↥(typeSet D (n+m)) :=
    ⟨fun k => s (Sum.inl k), Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩⟩
  let j : ↥(typeSet D n) :=
    ⟨fun k => s (Sum.inr k), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩⟩
  have ne := mul_ne_zero (coord_factor_ne i) (star_ne_zero.mpr (coord_factor_ne j))
  refine ⟨i,j,c / (coordFactor i * star (coordFactor j)), ?_⟩
  apply ContinuousMap.ext
  intro z
  change ev z (monomial s c) = _
  rw [mono_ev, coord_as_power, div_mul_cancel₀ _ ne]

theorem coord_bi (m n : ℕ) (i : ↥(typeSet D (n+m))) (j : ↥(typeSet D n)) (c : ℂ) :
    ∃ f : Poly D, BiOrder (n+m) n f ∧ field f = monomialPair m n i j c := by
  let s : D ⊕ D →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim i.val j.val)
  have a : (fun k => s (Sum.inl k)) = i.val := by funext k; simp [s]
  have b : (fun k => s (Sum.inr k)) = j.val := by funext k; simp [s]
  let d := c * (coordFactor i * star (coordFactor j))
  refine ⟨monomial s d, bi_mono d ?_ ?_, ?_⟩
  · rw [a]
    exact type_sum i.property
  · rw [b]
    exact type_sum j.property
  · apply ContinuousMap.ext
    intro z
    change ev z (monomial s d) = _
    rw [mono_ev, a, b, coord_as_power]

end SphereCalculus

#print axioms SphereCalculus.coordFactor
#print axioms SphereCalculus.coord_factor_ne
#print axioms SphereCalculus.coord_as_power
#print axioms SphereCalculus.bi_coord
#print axioms SphereCalculus.coord_bi
