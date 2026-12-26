import ReturnWindow
noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι ο τ β : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype τ] [DecidableEq τ] [Fintype β] [DecidableEq β]

omit [DecidableEq β] [DecidableEq ι] in
theorem sum_transport {T : Type} [Fintype T] (B : T → Matrix β ι ℂ) (M : Matrix ι ι ℂ) :
    (∑ j, B j * M * (B j)ᴴ).trace = ((∑ j, (B j)ᴴ * B j) * M).trace := by
  rw [Matrix.sum_mul,trace_sum,trace_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [trace_mul_comm, ← Matrix.mul_assoc]

omit [DecidableEq β] in
theorem zero_transport {T : Type} [Fintype T] (B : T → Matrix β ι ℂ) {M : Matrix ι ι ℂ}
    (hm : M.PosSemidef) (h : ((∑ j, (B j)ᴴ * B j) * M).trace = 0) (i : T) :
    B i * M = 0 := by
  rw [← sum_transport,trace_sum] at h
  have hr := congrArg Complex.re h
  rw [Complex.re_sum,Complex.zero_re] at hr
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => posSemidef_trace_re_nonneg (hm.mul_mul_conjTranspose_same (B j)))).mp
    hr i (Finset.mem_univ _)
  obtain ⟨Z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose] at hz
  have he : (B i * M * (B i)ᴴ).trace = 0 :=
    Complex.ext ht (posSemidef_trace_im_zero (hm.mul_mul_conjTranspose_same _))
  have hi : B i * M * (B i)ᴴ = (Z * (B i)ᴴ)ᴴ * (Z * (B i)ᴴ) := by
    rw [hz,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hi,trace_conjTranspose_mul_self_eq_zero_iff] at he
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at hh
  rw [hz,← Matrix.mul_assoc,hh,Matrix.zero_mul]

theorem carry_equal (Φ : CPTPMap ι ο) (U : Matrix ι τ ℂ) (V : Matrix ο β ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : ∀ j, V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U)
    {M : Matrix ι ι ℂ} (hm : M.PosSemidef)
    (ht : (Vᴴ * Φ.apply M * V).trace = (Uᴴ * M * U).trace) :
    (carry_channel Φ U V hu hv he).apply (Uᴴ * M * U) = Vᴴ * Φ.apply M * V := by
  let B := fun j => Vᴴ * Φ.kraus j
  let H := ∑ j, (B j)ᴴ * B j
  let W := 1 - U * Uᴴ
  have hsu : H * U = U := by
    unfold H
    rw [Matrix.sum_mul]
    have h (j) : (B j)ᴴ * B j * U = (Φ.kraus j)ᴴ * Φ.kraus j * U := by
      unfold B
      rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        Matrix.mul_assoc,he j,Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun j _ => h j),← Matrix.sum_mul,Φ.trace_preserving,Matrix.one_mul]
  have hs : Hᴴ = H := by simp only [H,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
  have hus : Uᴴ * H = Uᴴ := by
    have h := congrArg Matrix.conjTranspose hsu
    rwa [conjTranspose_mul,hs] at h
  have hw : Wᴴ * H * W = H - U * Uᴴ := by
    unfold W
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc U Uᴴ H,hus,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,Matrix.sub_mul,hsu,Matrix.mul_assoc U Uᴴ U,hu,Matrix.mul_one,
      sub_self,Matrix.zero_mul,sub_zero]
  have tr : Vᴴ * Φ.apply M * V = ∑ j, B j * M * (B j)ᴴ := by
    rw [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul]
    simp only [B,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hz : ((∑ j, (B j * W)ᴴ * (B j * W)) * M).trace = 0 := by
    have hgram : ∑ j, (B j * W)ᴴ * (B j * W) = Wᴴ * H * W := by
      unfold H
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [hgram,hw,Matrix.sub_mul,trace_sub,sub_eq_zero,Matrix.mul_assoc U,trace_mul_comm U]
    rw [tr,sum_transport] at ht
    exact ht
  have hx (j) : B j * U * Uᴴ * M = B j * M := by
    have hy := zero_transport (fun j => B j * W) hm hz j
    unfold W at hy
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_eq_zero,
      ← Matrix.mul_assoc (B j) U Uᴴ,eq_comm] at hy
  rw [tr,CPTPMap.apply,CPMap.apply]
  apply Finset.sum_congr rfl
  intro j _
  have hy : M * (B j * U * Uᴴ)ᴴ = M * (B j)ᴴ := by
    have eq := congrArg Matrix.conjTranspose (hx j)
    rwa [conjTranspose_mul,conjTranspose_mul (B j) M,hm.isHermitian.eq] at eq
  change B j * U * (Uᴴ * M * U) * (B j * U)ᴴ = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx j,Matrix.mul_assoc,
    ← conjTranspose_conjTranspose U,← conjTranspose_mul]
  simp only [conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc,hy,Matrix.mul_assoc (B j) M]

end LieMemory
