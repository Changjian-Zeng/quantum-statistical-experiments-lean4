import QuantumCommon.BinPPTBase

/-! Pure output rigidity under complete positivity with and without input transpose. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X Z : Sq I} {Y P : Sq G} {u : G → ℂ}

/-- Kraus operators send the input range into the range of the output.
    Thus the same left support constraint holds on all right multiples. -/
theorem binPPT_left (T : CPTPMap I G) (hz : Z.PosSemidef)
    (hp : P * T.apply Z = T.apply Z) (M : Sq I) :
    P * T.apply (Z * M) = T.apply (Z * M) := by
  have hk (i : Fin T.krausLen) : P * (T.kraus i * Z) = T.kraus i * Z := by
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨v,hv⟩ := kraus_mem_range T hz i
      (show Z *ᵥ (Pi.single j (1:ℂ)) ∈ LinearMap.range Z.mulVecLin from ⟨_,rfl⟩)
    change T.apply Z *ᵥ v = T.kraus i *ᵥ (Z *ᵥ Pi.single j (1:ℂ)) at hv
    simp only [← Matrix.mulVec_mulVec]
    rw [← hv, Matrix.mulVec_mulVec, hp]
  simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc (T.kraus i) Z, ← Matrix.mul_assoc P,
    ← Matrix.mul_assoc P, hk]

theorem binPPT_right (T : CPTPMap I G) (hz : Z.PosSemidef)
    (hP : P.IsHermitian) (hp : P * T.apply Z = T.apply Z) (M : Sq I) :
    T.apply (M * Z) * P = T.apply (M * Z) := by
  have h := congrArg Matrix.conjTranspose (binPPT_left T hz hp Mᴴ)
  simpa only [conjTranspose_mul, CPTPMap.apply_conjTranspose, hz.1.eq, hP.eq,
    conjTranspose_conjTranspose] using h

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem binPPT_line (h₁ : vecProj u * Y = Y) (h₂ : Y * vecProj u = Y) :
    Y = Y.trace • vecProj u := by
  have hv : (vecProj u * Y).trace = Y.trace := by rw [h₁]
  calc
    Y = vecProj u * Y * vecProj u := by rw [h₁,h₂]
    _ = Y.trace • vecProj u := by
      unfold vecProj at hv ⊢
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm] at hv
      rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, hv, vecMulVec_smul]

/-- Transpose reverses the two input factors. The second Kraus family
    therefore supplies the missing right support for the very same matrix. -/
theorem binPPT_support (T U : CPTPMap I G) (ht : ∀ A : Sq I, U.apply Aᵀ = T.apply A)
    (hz : Z.PosSemidef) (hu : star u ⬝ᵥ u = 1) (he : T.apply Z = vecProj u)
    (M : Sq I) : T.apply (binFlagProj Z * M) = (binFlagProj Z * M).trace • vecProj u := by
  obtain ⟨R,hR⟩ := binFlagProj_factor Z
  rw [hR, Matrix.mul_assoc]
  have hp : vecProj u * vecProj u = vecProj u := by
    unfold vecProj
    rw [vecMulVec_mul_vecMulVec,hu,one_smul]
  have hl := binPPT_left T hz (P := vecProj u) (by rw [he,hp]) (R*M)
  have hr := binPPT_right U hz.transpose (vecProj_isHermitian u)
    (by rw [ht,he,hp]) (R*M)ᵀ
  rw [← Matrix.transpose_mul, ht] at hr
  exact (binPPT_line hl hr).trans (by rw [T.apply_trace])

theorem binPPT_necessary (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hu : star u ⬝ᵥ u = 1) (h : binPPT X Z Y (vecProj u)) :
    (Y - (binMiss X Z : ℂ) • vecProj u).PosSemidef := by
  obtain ⟨T,U,ht,rfl,he⟩ := h
  let S := binFlagProj Z
  let W : Sq I := 1 - S
  have hs : Sᴴ = S := (binFlagProj_effect Z).1.1.eq
  have hw : Wᴴ = W := (binFlagProj_effect Z).2.1.eq
  have hws : W * S = 0 := by
    unfold W S binFlagProj
    rw [Matrix.sub_mul, Matrix.one_mul, arcOrbitProj_idem, sub_self]
  have ho : T.apply (S * (X * W)) = 0 := by
    have ht' : (S * (X * W)).trace = 0 := by
      rw [trace_mul_comm, Matrix.mul_assoc, hws, Matrix.mul_zero, trace_zero]
    exact (binPPT_support T U ht hz.1 hu he (X*W)).trans (by rw [ht', zero_smul])
  have ho' : T.apply (W * X * S) = 0 := by
    simpa only [CPTPMap.apply_conjTranspose,conjTranspose_mul,hs,hw,hx.1.1.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  have hn := T.apply_posSemidef (hx.1.mul_mul_conjTranspose_same W)
  rw [hw, show W * X * W = X - S * X - W * X * S from by
    unfold W
    rw [Matrix.mul_sub,Matrix.mul_one, Matrix.sub_mul,Matrix.one_mul],
    CPTPMap.apply_sub, CPTPMap.apply_sub, ho',sub_zero] at hn
  have hf : T.apply (S*X) = (binMiss X Z : ℂ) • vecProj u := by
    refine (binPPT_support T U ht hz.1 hu he X).trans ?_
    rw [(binFlagProj_effect Z).trace_real hx]
    rfl
  rwa [hf] at hn

end QuantumCommon
