import QuantumSpectral.SliceFunctions

noncomputable section
namespace QuantumSpectral
open WeakDual Set Matrix

variable {m : ℕ} {K : Set (Space m)} [CompactSpace K]

def characterMatrix (φ : characterSpace ℂ (uniformFunctions K)) : Space m :=
  Matrix.of fun i j => φ (restrictPolynomial K (Poly.entry i j))

theorem characterMatrix_continuous :
    Continuous (characterMatrix (K := K)) := by
  apply continuous_matrix
  intro i j
  exact (gelfandTransform ℂ (uniformFunctions K)
    (restrictPolynomial K (Poly.entry i j))).continuous

theorem character_polynomial (φ : characterSpace ℂ (uniformFunctions K))
    {p : Space m → ℂ} (hp : Poly p) :
    φ (restrictPolynomial K hp) = p (characterMatrix φ) := by
  induction hp with
  | const c => exact AlgHomClass.commutes φ c
  | entry i j => rfl
  | add hf hg ihf ihg =>
    change φ (restrictPolynomial K hf + restrictPolynomial K hg) = _
    rw [map_add,ihf,ihg]
  | mul hf hg ihf ihg =>
    change φ (restrictPolynomial K hf * restrictPolynomial K hg) = _
    rw [map_mul,ihf,ihg]

theorem character_in_hull (φ : characterSpace ℂ (uniformFunctions K)) :
    characterMatrix φ ∈ hull K := by
  have : Nonempty K := by
    by_contra h
    have he : (1 : uniformFunctions K) = 0 :=
      Subtype.ext (ContinuousMap.ext fun x => (h ⟨x⟩).elim)
    exact one_ne_zero (α := ℂ) (by rw [← map_one φ, he, map_zero])
  intro p hp b hb
  rw [← character_polynomial φ hp]
  refine (AlgHom.norm_apply_le_self φ _).trans ?_
  exact (ContinuousMap.norm_le_of_nonempty (restrictPolynomial K hp).val).mpr
    (fun x => hb x x.property)

theorem character_value (φ : characterSpace ℂ (uniformFunctions K))
    (x : K) (hx : x.val = characterMatrix φ) (g : uniformFunctions K) :
    φ g = g.val x := by
  have : Nonempty K := ⟨x⟩
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨p,hp,small⟩ := polynomial_close g _ (half_pos pos)
  have he : φ (restrictPolynomial K hp) = p x := by rw [character_polynomial,hx]
  have l : ‖φ g - p x‖ < ‖φ g - g.val x‖/2 := by
    rw [← he, ← map_sub]
    exact lt_of_le_of_lt (AlgHom.norm_apply_le_self φ _) small
  have r : ‖g.val x - p x‖ < ‖φ g - g.val x‖/2 :=
    lt_of_le_of_lt ((g.val - (restrictPolynomial K hp).val).norm_coe_le_norm x) small
  have h := norm_sub_le_norm_sub_add_norm_sub (φ g) (p x) (g.val x)
  rw [norm_sub_rev (p x)] at h
  linarith

theorem character_exact (hk : hull K = K) (φ : characterSpace ℂ (uniformFunctions K)) :
    ∃ x : K, φ = pointCharacter x := by
  have h : characterMatrix φ ∈ K := by
    have mem := character_in_hull φ
    rw [hk] at mem
    exact mem
  exact ⟨⟨_,h⟩, CharacterSpace.ext (character_value φ ⟨_,h⟩ rfl)⟩

theorem point_matrix (x : K) : characterMatrix (pointCharacter x) = x.val := rfl

private theorem trace_poly :
    Poly (fun Z : Space m => Z.trace) :=
  poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)

/-- The principal equation defining the trace slice. -/
def traceDifference (K : Set (Space m)) [CompactSpace K] (t : ℝ) : uniformFunctions K :=
  restrictPolynomial K (trace_poly.sub (Poly.const (t:ℂ)))

theorem character_trace (φ : characterSpace ℂ (uniformFunctions K)) (t : ℝ) :
    φ (traceDifference K t) = 0 ↔ (characterMatrix φ).trace = (t:ℂ) := by
  rw [traceDifference,character_polynomial,sub_eq_zero]

theorem trace_character_iff (hk : hull K = K) (φ : characterSpace ℂ (uniformFunctions K))
    (t : ℝ) : φ (traceDifference K t) = 0 ↔
      ∃ x : TraceSlice K t, φ = pointCharacter (K := K) ⟨x.val,x.property.1⟩ := by
  rw [character_trace]
  constructor
  · intro hx
    obtain ⟨x,rfl⟩ := character_exact hk φ
    rw [point_matrix] at hx
    exact ⟨⟨x.val,x.property,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    rw [point_matrix]
    exact x.property.2

theorem slice_of_character (h : CharacterInterpolation) (m : ℕ) : SliceExtension m := by
  intro K kc kh t _ U cu
  have : CompactSpace K := isCompact_iff_compactSpace.mp kc
  let A := uniformFunctions K
  let F := {φ : characterSpace ℂ A // φ (traceDifference K t) = 0}
  let project : F → TraceSlice K t := fun φ =>
    ⟨characterMatrix φ.val,by
      have mem := character_in_hull φ.val
      rw [kh] at mem
      exact mem,
      (character_trace φ.val t).mp φ.property⟩
  have pc : Continuous project := (characterMatrix_continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨b,h0,h1⟩ := h A (traceDifference K t) (project ⁻¹' U) (cu.preimage pc)
  obtain ⟨f,app,ev⟩ := uniform_extension b
  let e : TraceSlice K t → F := fun x =>
    ⟨pointCharacter ⟨x.val,x.property.1⟩,
      (character_trace _ t).mpr (by rw [point_matrix]; exact x.property.2)⟩
  have inv (x : TraceSlice K t) : project (e x) = x := Subtype.ext (point_matrix _)
  have at_x (x : TraceSlice K t) : f x.val = (e x).val b :=
    ev ⟨x.val,x.property.1⟩
  refine ⟨f,app,?_,?_⟩
  · intro x hx
    rw [at_x]
    exact h0 _ (show project (e x) ∈ U by rwa [inv])
  · intro x hx
    rw [at_x]
    exact h1 _ (show project (e x) ∉ U by rwa [inv])

end QuantumSpectral
