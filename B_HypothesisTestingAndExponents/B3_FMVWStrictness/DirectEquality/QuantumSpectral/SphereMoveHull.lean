import QuantumSpectral.OrbitFlat
import QuantumSpectral.PriorsCompact

/-! A transitive family with invariant pairings has a constant pairing
with its convex hull point of minimum norm. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι]

private theorem sphere_parallelogram (P Q : Mat ι) :
    sq (P - Q) + 4 * sq ((1/2 : ℝ) • P + (1/2 : ℝ) • Q) = 2 * sq P + 2 * sq Q := by
  rw [← smul_add]
  simp only [sq, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Complex.smul_re, smul_eq_mul, conjTranspose_add, conjTranspose_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

private theorem sphere_unique {S : Set (Mat ι)} (hS : Convex ℝ S)
    {P Q : Mat ι} (hp : P ∈ S) (hq : Q ∈ S)
    (hmin : IsMinOn sq S P) (he : sq Q = sq P) : P = Q := by
  have hm : sq P ≤ sq ((1/2 : ℝ) • P + (1/2 : ℝ) • Q) :=
    hmin (hS hp hq (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num))
  have hh := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P-Q)).trace_nonneg
  have hn : 0 ≤ sq (P-Q) := hh.1
  have hz : sq (P-Q) = 0 := by linarith only [hn, hm, he, sphere_parallelogram P Q]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hz hh.2.symm))

private def pairing (P Q : Mat ι) := (Pᴴ * Q).trace.re

private theorem pair_left (a b : ℝ) (P Q R : Mat ι) :
    pairing (a • P + b • Q) R = a * pairing P R + b * pairing Q R := by
  simp only [pairing, conjTranspose_add, conjTranspose_smul, star_trivial,
    Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul]

private theorem pair_right (a b : ℝ) (P Q R : Mat ι) :
    pairing P (a • Q + b • R) = a * pairing P Q + b * pairing P R := by
  simp only [pairing, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]

variable {K : Type} {S : Set K} {A : K → Mat ι}

/-- Transport a mixture and all its pairings by the same change of labels. -/
private theorem move_mixture (U : K → K) (hs : MapsTo U S S)
    (he : ∀ x y, pairing (A x) (A y) = pairing (A (U x)) (A (U y)))
    {P : Mat ι} (hp : P ∈ convexHull ℝ (A '' S)) :
    ∃ Q ∈ convexHull ℝ (A '' S), sq Q = sq P ∧
      ∀ x, pairing (A x) P = pairing (A (U x)) Q := by
  let H := convexHull ℝ (A '' S)
  let related (P Q : Mat ι) := ∀ x, pairing (A x) P = pairing (A (U x)) Q
  let T : Set (Mat ι) := {P | ∃ Q ∈ H, related P Q ∧
    ∀ R V, related R V → pairing P R = pairing Q V}
  have cv : Convex ℝ T := by
    rintro P ⟨Q,hq,h1,h2⟩ R ⟨V,hv,h3,h4⟩ a b ha hb hab
    refine ⟨a • Q + b • V, convex_convexHull ℝ _ hq hv ha hb hab, ?_, ?_⟩
    · intro x
      rw [pair_right, pair_right, h1 x, h3 x]
    · intro B C hbc
      rw [pair_left, pair_left, h2 B C hbc, h4 B C hbc]
  have sub : A '' S ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨A (U x), subset_convexHull ℝ _ (mem_image_of_mem A (hs hx)),
      fun y => he y x, fun _ _ h => h x⟩
  obtain ⟨Q,hq,h1,h2⟩ := convexHull_min sub cv hp
  exact ⟨Q,hq,(h2 P Q h1).symm,h1⟩

theorem sphere_hull (hs : S.Nonempty) (hc : IsCompact (A '' S))
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∃ U : K → K, U x = y ∧ MapsTo U S S ∧
      ∀ s t, ((A s)ᴴ * A t).trace.re = ((A (U s))ᴴ * A (U t)).trace.re) :
    ∃ P ∈ convexHull ℝ (A '' S), ∀ x ∈ S, ((A x)ᴴ * P).trace.re = sq P := by
  have sc : Continuous (sq (ι := ι)) :=
    Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.mul continuous_id).matrix_trace)
  obtain ⟨P,hp,hmin⟩ := (compact_hull hc).exists_isMinOn
    ((hs.image A).mono (subset_convexHull ℝ _)) sc.continuousOn
  refine ⟨P,hp,fun x hx => ?_⟩
  let L : Set (Mat ι) := {Q | pairing (A x) P = pairing Q P}
  have cv : Convex ℝ L := by
    intro Q hq R hr a b _ _ hab
    change pairing (A x) P = pairing (a • Q + b • R) P
    change pairing (A x) P = pairing Q P at hq
    change pairing (A x) P = pairing R P at hr
    rw [pair_left, ← hq, ← hr, ← add_mul, hab, one_mul]
  have sub : A '' S ⊆ L := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨U,e,hu,he⟩ := hm x hx y hy
    obtain ⟨Q,hq,hq',eq⟩ := move_mixture (A := A) U hu he hp
    have h := eq x
    rw [e, ← sphere_unique (convex_convexHull ℝ _) hp hq hmin hq'] at h
    exact h
  exact convexHull_min sub cv hp

end QuantumSpectral
