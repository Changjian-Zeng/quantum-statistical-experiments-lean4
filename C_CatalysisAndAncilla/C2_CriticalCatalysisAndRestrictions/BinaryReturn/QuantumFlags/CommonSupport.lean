import QuantumFlags.FlagEquivalence
import QuantumFlags.ChannelOps

/-! Equality of input kernels yields a common isometric representation and
reduces pure-component returns to classical ones. The compression channel
includes all complementary branches. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder Kronecker

variable {I L O : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype O] [DecidableEq O]

omit [DecidableEq L] in
theorem embed_channel (W : Matrix L I ℂ) (hw : Wᴴ * W = 1) (X Y : Matrix I I ℂ) :
    CommonChannel X Y (W * X * Wᴴ) (W * Y * Wᴴ) :=
  ⟨Unit, inferInstance, fun _ => W, by simpa using hw, by simp, by simp⟩

/-- Use the adjoint on the range, sending the complementary subspace to
one fixed coordinate. Both inputs are compressed by the same channel. -/
theorem compress_channel (W : Matrix L I ℂ) (hw : Wᴴ * W = 1)
    (i₀ : I) (X Y : Matrix I I ℂ) :
    CommonChannel (W * X * Wᴴ) (W * Y * Wᴴ) X Y := by
  let D : Matrix L L ℂ := 1 - W * Wᴴ
  have dh : Dᴴ = D := by simp [D]
  have dw : D * W = 0 := by
    rw [show D = 1 - W * Wᴴ from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hw, Matrix.mul_one, sub_self]
  have dd : D * D = D := by
    calc
      _ = D * (1 - W * Wᴴ) := rfl
      _ = D := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, dw, Matrix.zero_mul, sub_zero]
  let A := fun l : L => Matrix.of fun i : I => fun k : L =>
    if i = i₀ then (if k = l then (1 : ℂ) else 0) else 0
  have tp : ∑ l, (A l)ᴴ * A l = 1 := by
    ext k m
    simp [Matrix.sum_apply, Matrix.mul_apply, A, Matrix.one_apply,
      apply_ite star, mul_ite, eq_comm]
  let K := Sum.elim (fun _ : Unit => Wᴴ) (fun l => A l * D)
  have act (Z : Matrix I I ℂ) :
      ∑ r, K r * (W * Z * Wᴴ) * (K r)ᴴ = Z := by
    rw [Fintype.sum_sum_type]
    have zero (l) : A l * D * (W * Z * Wᴴ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, dw]
      simp
    have main : Wᴴ * (W * Z * Wᴴ) * W = Z := by
      rw [← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul,
        Matrix.mul_assoc, hw, Matrix.mul_one]
    simp [K,zero,main]
  refine ⟨Unit ⊕ L, inferInstance, K, ?_, act X, act Y⟩
  have aux : ∑ l, (A l * D)ᴴ * (A l * D) = D := by
    calc
      _ = Dᴴ * (∑ l, (A l)ᴴ * A l) * D := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = D := by rw [tp, Matrix.mul_one, dh, dd]
  rw [Fintype.sum_sum_type]
  simp only [K, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Matrix.conjTranspose_conjTranspose, aux]
  exact add_sub_cancel _ _

theorem common_support_iff (W : Matrix L I ℂ)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (hw : Wᴴ * W = 1)
    (hx : X.PosDef) (hy : Y.PosDef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn (W * X * Wᴴ) (W * Y * Wᴴ) U V ↔
      HasClassicalReturn (W * X * Wᴴ) (W * Y * Wᴴ) U V := by
  refine ⟨?_, classical_to_pure _ _ _ _⟩
  rintro ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,ret⟩
  have pure : HasPureReturn X Y U V :=
    ⟨J,H,fj,dj,fh,dh,a,b,x,y,hf,channel_comp
      (channel_keep (embed_channel W hw X Y) (rayState a x) (rayState b y)) ret⟩
  obtain ⟨S,fs,ds,p,q,hp,hq,mp,mq,c⟩ :=
    (pure_iff_classical X Y U V hx hy tx ty tu tv).mp pure
  have ne : Nonempty I := by
    by_contra h
    let _ : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    simp [Matrix.trace] at tx
  obtain ⟨i₀⟩ := ne
  exact ⟨S,fs,ds,p,q,hp,hq,mp,mq,channel_comp
    (channel_keep (compress_channel W hw i₀ X Y) (labelState p) (labelState q)) c⟩

private theorem positive_factor (X : Matrix L L ℂ) (hx : X.PosSemidef) :
    ∃ (S : Finset L) (W : Matrix L S ℂ) (D : Matrix S S ℂ),
      Wᴴ * W = 1 ∧ D.PosDef ∧ X = W * D * Wᴴ := by
  let u : Matrix L L ℂ := hx.isHermitian.eigenvectorUnitary
  let d := hx.isHermitian.eigenvalues
  have unit : uᴴ * u = 1 :=
    Unitary.star_mul_self_of_mem hx.isHermitian.eigenvectorUnitary.2
  have spec : X = u * diagonal (fun i => (d i : ℂ)) * uᴴ := by
    have h := hx.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  let S := Finset.univ.filter fun j => 0 < d j
  let C : Matrix L S ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  let D : Matrix S S ℂ := diagonal fun j => (d j : ℂ)
  have ci : Cᴴ * C = 1 := by
    ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j.val (Finset.mem_univ _) (by
      intro i _ hi
      simp [C,hi])]
    by_cases h : j = k
    · subst k
      simp [C]
    · have hn : j.val ≠ k.val := fun e => h (Subtype.ext e)
      simp [C,h,hn]
  have de : diagonal (fun i => (d i : ℂ)) = C * D * Cᴴ := by
    ext i k
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ S
    · let j : ↥S := ⟨i,hi⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
        intro m _ hm
        have ne : i ≠ (m : L) := fun he => hm (Subtype.ext he.symm)
        simp [C,D,Matrix.mul_diagonal,ne])]
      simp [C,D,j,Matrix.mul_diagonal,Matrix.diagonal_apply,eq_comm]
    · have ze : d i = 0 := le_antisymm
        (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hp⟩))
        (hx.eigenvalues_nonneg i)
      rw [Finset.sum_eq_zero (by
        intro m _
        have ne : i ≠ (m : L) := fun he => hi (he.symm ▸ m.property)
        simp [C,D,Matrix.mul_diagonal,ne])]
      simp [Matrix.diagonal_apply,ze]
  refine ⟨S,u*C,D,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, unit,
      Matrix.one_mul, ci]
  · exact PosDef.diagonal fun j =>
      Complex.pos_iff.mpr ⟨(Finset.mem_filter.mp j.property).2,rfl⟩
  · rw [spec,de,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

omit [DecidableEq L] in
private theorem compress_identity (W : Matrix L I ℂ) (hw : Wᴴ * W = 1)
    (X : Matrix I I ℂ) : Wᴴ * (W * X * Wᴴ) * W = X := by
  rw [← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul,
    Matrix.mul_assoc, hw, Matrix.mul_one]

private theorem shared_compression (X Y : Matrix L L ℂ) (hy : Y.PosSemidef)
    (ker : ∀ v : L → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (W : Matrix L I ℂ) (D : Matrix I I ℂ)
    (hw : Wᴴ * W = 1) (hd : D.PosDef) (fac : X = W * D * Wᴴ) :
    (Wᴴ * Y * W).PosDef ∧ Y = W * (Wᴴ * Y * W) * Wᴴ := by
  let P := W * Wᴴ
  have xp : X * P = X := by
    rw [fac]
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul]
  have yp : Y * P = Y := by
    have z : Y * (1 - P) = 0 := by
      have xz : X * (1 - P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,xp,sub_self]
      ext i j
      have e : X *ᵥ (fun k => (1-P) k j) = 0 := by
        funext k
        exact congrArg (fun A : Matrix L L ℂ => A k j) xz
      exact congrFun ((ker _).mp e) i
    rw [Matrix.mul_sub, Matrix.mul_one] at z
    exact (sub_eq_zero.mp z).symm
  have py : P * Y = Y := by
    have h := congrArg Matrix.conjTranspose yp
    simpa only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hy.isHermitian.eq] using h
  constructor
  · have sem := hy.conjTranspose_mul_mul_same W
    apply PosDef.of_dotProduct_mulVec_pos sem.isHermitian
    intro v hv
    apply lt_of_le_of_ne (sem.dotProduct_mulVec_nonneg v)
    intro hz
    have annih := sem.dotProduct_mulVec_zero_iff.mp hz.symm
    have yw : Y *ᵥ (W *ᵥ v) = 0 := by
      have h := congrArg (fun u => W *ᵥ u) annih
      unfold P at py
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, py, Matrix.mulVec_zero] using h
    have xw := (ker _).mpr yw
    have h := congrArg (fun u => Wᴴ *ᵥ u) xw
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, fac,
      compress_identity W hw D, Matrix.mulVec_zero] at h
    exact (hd.dotProduct_mulVec_pos hv).ne' (by rw [h,dotProduct_zero])
  · calc
      Y = P * Y * P := by rw [py,yp]
      _ = _ := by simp only [P,Matrix.mul_assoc]

omit [DecidableEq L] in
private theorem compressed_trace (W : Matrix L I ℂ) (hw : Wᴴ * W = 1)
    (X : Matrix I I ℂ) : (W * X * Wᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle,hw,Matrix.one_mul]

/-- Equality of the two input kernels supplies the isometric representation.
The two output matrices are required only to have unit trace. -/
theorem same_kernel_iff (X Y : Matrix L L ℂ) (U V : Matrix O O ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v : L → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ HasClassicalReturn X Y U V := by
  obtain ⟨S,W,D,hw,hd,fac⟩ := positive_factor X hx
  obtain ⟨he,fy⟩ := shared_compression X Y hy ker W D hw hd fac
  rw [fac, compressed_trace W hw] at tx
  have te := (compressed_trace W hw (Wᴴ * Y * W)).symm.trans
    ((congrArg Matrix.trace fy.symm).trans ty)
  rw [fac,fy]
  exact common_support_iff W D (Wᴴ * Y * W) U V hw hd he tx te tu tv

end QuantumFlags
