import QuantumSpectral.MeetMid

noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d n : ℕ} {ι : Type}

/-- Tensor powers of rectangular Gram factors use unsorted column words. -/
def midWord (A : Matrix (Fin d) ι ℂ) (n : ℕ) :
    Matrix (Fin (d^n)) (Fin n → ι) ℂ :=
  of fun i k => ∏ t, A (tupleEquivPow d n i t) (k t)

theorem midWord_mul [Fintype ι] (A B : Matrix (Fin d) ι ℂ) (n : ℕ) :
    matTensorPow (A * Bᴴ) n = midWord A n * (midWord B n)ᴴ := by
  ext i j
  obtain ⟨u,rfl⟩ := (tupleEquivPow d n).symm.surjective i
  obtain ⟨v,rfl⟩ := (tupleEquivPow d n).symm.surjective j
  rw [matTensorPow_apply_tuple]
  simp only [Matrix.mul_apply, conjTranspose_apply, midWord, of_apply,
    Equiv.apply_symm_apply, Fintype.prod_sum, Finset.prod_mul_distrib, star_prod]

variable {X Z Y : Space d}

theorem mid_blocks (hb : (fromBlocks X Z Z Y).PosSemidef) (n : ℕ) :
    (matTensorPow X n + matTensorPow Y n -
      (matTensorPow Z n + matTensorPow Z n)).PosSemidef := by
  let K := fromBlocks X Z Z Y
  let D := CFC.sqrt K
  have hd : Dᴴ = D := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have he : D * Dᴴ = K := by rw [hd]; exact CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let g (a : Fin d → Fin d ⊕ Fin d) := D.submatrix a id
  have gg (a b : Fin d → Fin d ⊕ Fin d) :
      g a * (g b)ᴴ = K.submatrix a b := by
    unfold g
    rw [conjTranspose_submatrix, ← Matrix.submatrix_mul D Dᴴ a id b Function.bijective_id, he]
  have e₁ : g Sum.inl * (g Sum.inl)ᴴ = X := gg _ _
  have e₂ : g Sum.inr * (g Sum.inr)ᴴ = Y := gg _ _
  have e₃ : g Sum.inl * (g Sum.inr)ᴴ = Z := gg _ _
  have e₄ : g Sum.inr * (g Sum.inl)ᴴ = Z := gg _ _
  have h := posSemidef_self_mul_conjTranspose
    (midWord (g Sum.inl) n - midWord (g Sum.inr) n)
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ← midWord_mul, ← midWord_mul, ← midWord_mul, ← midWord_mul, e₁,e₂,e₃,e₄] at h
  convert h using 1
  abel

/-- Every positive off-diagonal block stays in the common region. -/
theorem bare_mid_blocks {E : Set (Space d)} (a : X ∈ bareRegion E)
    (b : Y ∈ bareRegion E) (pz : Z.PosSemidef) (hb : (fromBlocks X Z Z Y).PosSemidef) :
    Z ∈ bareRegion E := by
  refine ⟨pz, ?_⟩
  intro n f ht
  obtain ⟨i,hi⟩ := a.2 n f ht
  obtain ⟨j,hj⟩ := b.2 n f ht
  have av : f Z + f Z ≤ f X + f Y := by
    obtain ⟨T,pt,eq⟩ := ht
    rw [eq X a.1, eq Y b.1, eq Z pz]
    have w := expectation_positive (mid_blocks hb n) pt
    simp only [expectation, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add,
      Complex.sub_re, Complex.add_re, sub_nonneg] at w
    exact w
  rcases le_total (f X) (f Y) with l | l
  · exact ⟨j,le_trans (by linarith) hj⟩
  · exact ⟨i,le_trans (by linarith) hi⟩

end QuantumSpectral

#print axioms QuantumSpectral.midWord
#print axioms QuantumSpectral.midWord_mul
#print axioms QuantumSpectral.mid_blocks
#print axioms QuantumSpectral.bare_mid_blocks
