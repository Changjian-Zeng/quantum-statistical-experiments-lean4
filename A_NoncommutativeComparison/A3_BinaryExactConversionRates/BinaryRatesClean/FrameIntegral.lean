import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert MeasureTheory CongruentForms
set_option maxHeartbeats 1800000

theorem integral_quadratic {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {D : Type} [Fintype D] {A : S → Sq D} {P : Sq D} {c : ℂ}
    (fi : ∀ a b, Integrable (fun z => A z a b) μ)
    (e : ∀ a b, c * (∫ z, A z a b ∂μ) = P a b) (j : D → ℂ) :
    Integrable (fun z => star j ⬝ᵥ (A z *ᵥ j)) μ ∧
      c * (∫ z, star j ⬝ᵥ (A z *ᵥ j) ∂μ) = star j ⬝ᵥ (P *ᵥ j) := by
  let F := fun a b z => star (j a) * (A z a b * j b)
  have sum : (fun z => star j ⬝ᵥ (A z *ᵥ j)) = fun z => ∑ a, ∑ b, F a b z := by
    funext z
    simp only [mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, F]
  have it (a b : D) : Integrable (F a b) μ :=
    ((fi a b).mul_const (j b)).const_mul (star (j a))
  have row (a : D) : Integrable (fun z => ∑ b, F a b z) μ :=
    integrable_finsetSum _ (fun b _ => it a b)
  rw [sum]
  refine ⟨integrable_finsetSum _ (fun a _ => row a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => row a), Finset.mul_sum]
  simp only [mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => it a b), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold F
  rw [integral_const_mul, integral_mul_const, ← e a b]
  ring

theorem frame_integral {D : Type} [Fintype D] [DecidableEq D] {μ : Measure (D → ℂ)}
    {m : ℕ} (fi : ∀ a b, Integrable (fun z => wordVector z m a * star (wordVector z m b)) μ)
    (e : ∀ a b, (sizeAt D m : ℂ) * (∫ z, wordVector z m a * star (wordVector z m b) ∂μ) =
      (symColumn D m * (symColumn D m)ᴴ) a b)
    {j : (Fin m → D) → ℂ} (v : symmetricWord D m j) :
    Integrable (fun z => amplitude z m j) μ ∧
      (star j ⬝ᵥ j).re = sizeAt D m * (∫ z, amplitude z m j ∂μ) := by
  let A := fun z : D → ℂ => vecMulVec (wordVector z m) (star (wordVector z m))
  obtain ⟨int, eq⟩ := integral_quadratic (A := A) (c := (sizeAt D m : ℂ))
    (P := symColumn D m * (symColumn D m)ᴴ) fi e j
  have proj : (symColumn D m * (symColumn D m)ᴴ) *ᵥ j = j := by
    obtain ⟨w, hw⟩ := v
    rw [hw, mulVec_mulVec, Matrix.mul_assoc, sym_iso, Matrix.mul_one]
  have amp : (fun z => amplitude z m j) = fun z => RCLike.re (star j ⬝ᵥ (A z *ᵥ j)) := by
    funext z
    exact (outer_form (wordVector z m) j).symm
  rw [proj] at eq
  rw [amp]
  refine ⟨int.re, ?_⟩
  rw [integral_re int, ← eq, Complex.re_ofReal_mul]
  rfl

end CircleLimits
#print axioms CircleLimits.integral_quadratic
#print axioms CircleLimits.frame_integral
