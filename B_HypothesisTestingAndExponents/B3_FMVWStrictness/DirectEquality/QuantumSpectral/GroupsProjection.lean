import QuantumSpectral.GroupsWords

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]

def tagMask (t : Fin d → J) (j : J) (i : Fin d) : ℂ :=
  if t i = j then 1 else 0

def tagProjection (U : Space d) (t : Fin d → J) (j : J) : Space d :=
  U * diagonal (tagMask t j) * Uᴴ

omit [Fintype J] in
theorem tag_projection_herm (U : Space d) (t : Fin d → J) (j : J) :
    (tagProjection U t j)ᴴ = tagProjection U t j := by
  have starMask : star (tagMask t j) = tagMask t j := by
    funext i
    by_cases h : t i = j <;> simp [tagMask,h]
  simp only [tagProjection,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,starMask,Matrix.mul_assoc]

theorem group_conjugate {U : Space d} (hu : Uᴴ * U = 1) (a c : Fin d → ℂ) :
    U * diagonal a * Uᴴ * (U * diagonal c * Uᴴ) =
      U * diagonal (fun i => a i * c i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * diagonal a) Uᴴ,
    hu,Matrix.mul_one,Matrix.mul_assoc U,diagonal_mul_diagonal]

omit [Fintype J] in
theorem tag_projection_idem {U : Space d} (hu : Uᴴ * U = 1) (t : Fin d → J) (j : J) :
    tagProjection U t j * tagProjection U t j = tagProjection U t j := by
  have e : (fun i => tagMask t j i * tagMask t j i) = tagMask t j := by
    funext i
    by_cases h : t i = j <;> simp [tagMask,h]
  unfold tagProjection
  rw [group_conjugate hu,e]

theorem tag_projection_total {U : Space d} (hu : U * Uᴴ = 1) (t : Fin d → J) :
    ∑ j, tagProjection U t j = 1 := by
  have e : ∑ j, diagonal (tagMask t j) = 1 := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [Matrix.sum_apply,tagMask]
    · simp [Matrix.sum_apply,h]
  unfold tagProjection
  rw [← Finset.sum_mul,← Finset.mul_sum,e,Matrix.mul_one,hu]

omit [Fintype J] in
theorem tag_projection_eval {U : Space d} (hu : Uᴴ * U = 1) (t : Fin d → J)
    (x : J → ℂ) (j : J) :
    U * diagonal (fun i => x (t i)) * Uᴴ * tagProjection U t j =
      x j • tagProjection U t j := by
  have e : (fun i => x (t i) * tagMask t j i) = x j • tagMask t j := by
    funext i
    by_cases h : t i = j <;> simp [tagMask,h]
  unfold tagProjection
  rw [group_conjugate hu,e,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

/-- Any grouped spectral partition. Empty groups are allowed, as are zero
eigenvalues and groups with equal eigenvalues. -/
theorem splitting_from_tags {B U : Space d} (pb : B.PosSemidef)
    (hu : Uᴴ * U = 1) (uh : U * Uᴴ = 1) (t : Fin d → J) (b : J → ℝ)
    (hn : ∀ j, 0 ≤ b j)
    (diag : B = U * diagonal (fun i => (b (t i) : ℂ)) * Uᴴ) :
    Nonempty (Splitting B J) := by
  refine ⟨⟨tagProjection U t,b,hn,tag_projection_herm U t,tag_projection_idem hu t,
    tag_projection_total uh t,?_,?_⟩⟩
  · intro j
    rw [diag]
    exact tag_projection_eval hu t (fun k => (b k : ℂ)) j
  · intro s hs j
    have e (i) : (if 0 < b (t i) then b (t i) ^ s else 0) = b (t i) ^ s := by
      rcases (hn (t i)).eq_or_lt with h|h
      · simp [← h,Real.zero_rpow hs]
      · simp [h]
    rw [matPosRpow_eq_of_unitary_diag pb.isHermitian hu uh (fun i => b (t i)) diag s]
    simp only [e]
    exact tag_projection_eval hu t (fun k => ((b k ^ s : ℝ) : ℂ)) j

theorem tensor_splitting {B : Space m} (pb : B.PosSemidef) (n : ℕ) :
    Nonempty (Splitting (matTensorPow B n) (Fin m → Fin (n+1))) := by
  obtain ⟨U,b,hu,uh,hn,diag⟩ := tensor_diag_spectral pb n
  exact splitting_from_tags (tensor_positive pb n) hu uh (spectralTag m n) b hn diag

theorem spectral_group_card (m n : ℕ) :
    Fintype.card (Fin m → Fin (n+1)) = (n+1)^m := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end QuantumSpectral

#print axioms QuantumSpectral.tagMask
#print axioms QuantumSpectral.tagProjection
#print axioms QuantumSpectral.tag_projection_herm
#print axioms QuantumSpectral.group_conjugate
#print axioms QuantumSpectral.tag_projection_idem
#print axioms QuantumSpectral.tag_projection_total
#print axioms QuantumSpectral.tag_projection_eval
#print axioms QuantumSpectral.splitting_from_tags
#print axioms QuantumSpectral.tensor_splitting
#print axioms QuantumSpectral.spectral_group_card
