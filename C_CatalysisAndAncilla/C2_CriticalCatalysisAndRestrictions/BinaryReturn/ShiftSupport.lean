import ShiftFrame

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {P L R A B : Matrix O O ℂ}

theorem subface (hu : U.PosSemidef) (hv : V.PosSemidef) :
    InFace (U+V) V := by
  intro M e
  have z := congrArg (fun D => D * Mᴴ) e
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.zero_mul] at z
  exact erase hv M (le_antisymm
    ((le_add_of_nonneg_left (hu.mul_mul_conjTranspose_same M).nonneg).trans z.le)
    (hv.mul_mul_conjTranspose_same M).nonneg)

omit [DecidableEq O] in
theorem face_chain (a : InFace V U) (b : InFace U A) : InFace V A :=
  fun M w => b M (a M w)

theorem face_heredity (hu : U.PosSemidef) (h : r • U ≤ V) (hr : 0 < r) :
    InFace V U := by
  intro M e
  have z := ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same M).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,e,Matrix.zero_mul,Matrix.mul_smul,Matrix.smul_mul,
    sub_nonneg] at z
  have a := le_antisymm z (smul_nonneg hr.le (hu.mul_mul_conjTranspose_same M).nonneg)
  exact erase hu M ((smul_eq_zero.mp a).resolve_left hr.ne')

theorem face_compress (hu : U.PosSemidef) (hv : V.PosSemidef) (f : Frame U V P)
    (A : Matrix O O ℂ) : InFace (U+V) (compress P V A) := by
  intro M e
  rw [compress,Matrix.mul_add,← Matrix.mul_assoc M,← Matrix.mul_assoc M,
    f.face M e,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_smul,(subface hu hv) M e,
    smul_zero,zero_add]

theorem face_fixed (f : Frame U V P) (h : InFace V A) : InFace V (compress P V A) := by
  intro M e
  have g : P * V = V := by
    calc
      _ = P*(P*V*P) := by rw [f.right]
      _ = V := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.idem,f.right]
  have w : M*P*V = 0 := by rw [Matrix.mul_assoc,g,e]
  rw [compress,Matrix.mul_add,← Matrix.mul_assoc M,← Matrix.mul_assoc M,
    h _ w,Matrix.zero_mul,Matrix.mul_smul,e,smul_zero,zero_add]

omit [DecidableEq O] in
theorem face_each (M : Instrument I O) (hy : Y.PosSemidef) (hv : V.PosSemidef)
    (g : M.face Y V) (i : M.J) : InFace V (M.branch Y i) := by
  intro A h
  have u := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,hv.isHermitian.eq,conjTranspose_zero] at u
  have v : Y * (M.K i)ᴴ * Aᴴ = 0 := by
    rw [Matrix.mul_assoc]
    ext j k
    have e : V *ᵥ (Aᴴ.col k) = 0 := by
      ext l
      simpa [Matrix.mul_apply,mulVec,dotProduct] using congrArg (fun B => B l k) u
    have b := g i (Aᴴ.col k) e
    exact congrFun b j
  have w := congrArg Matrix.conjTranspose v
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    hy.isHermitian.eq,conjTranspose_zero] at w
  rw [Instrument.branch,← Matrix.mul_assoc,w,Matrix.zero_mul]

end SlopeSufficiency
