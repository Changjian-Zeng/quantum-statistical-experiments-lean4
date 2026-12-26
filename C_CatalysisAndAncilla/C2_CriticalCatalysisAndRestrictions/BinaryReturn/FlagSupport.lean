import FlagCommon

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O R J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype R] [Fintype J] [DecidableEq J] {X Y : Matrix I I ℂ}

omit [Fintype O] [DecidableEq O] in
theorem erase (hx : X.PosSemidef) (A : Matrix O I ℂ) (h : A * X * Aᴴ = 0) : A * X = 0 := by
  have a : A * CFC.sqrt X * (A * CFC.sqrt X)ᴴ = 0 := by
    rw [conjTranspose_mul,(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc A,CFC.sqrt_mul_sqrt_self X hx.nonneg,h]
  have b := Matrix.self_mul_conjTranspose_eq_zero.mp a
  rw [← CFC.sqrt_mul_sqrt_self X hx.nonneg,← Matrix.mul_assoc,b,Matrix.zero_mul]

omit [DecidableEq O] in
theorem family_zero (hx : X.PosSemidef) (K : R → Matrix O I ℂ)
    (h : (applyFamily K X).trace = 0) : ∀ r, K r * X = 0 := by
  have z := (family_pos K hx).trace_eq_zero_iff.mp h
  exact fun r => erase hx (K r) ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (hx.mul_mul_conjTranspose_same (K i)).nonneg)).mp z r (Finset.mem_univ _))

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem transfer (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (A : Matrix O I ℂ) (h : A * Y = 0) :
    A * X = 0 := by
  have b := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,hy.isHermitian.eq,conjTranspose_zero] at b
  have c : X * Aᴴ = 0 := by
    ext i j
    have z : Y *ᵥ (fun k => Aᴴ k j) = 0 := by
      funext l
      exact congrArg (fun M => M l j) b
    exact congrFun (ker _ z) i
  have d := congrArg Matrix.conjTranspose c
  rwa [conjTranspose_mul,hx.isHermitian.eq,conjTranspose_conjTranspose,conjTranspose_zero] at d

def rest (W : Matrix I J ℂ) := 1 - W * Wᴴ

omit [DecidableEq J] [Fintype I] in
theorem rest_adj (W : Matrix I J ℂ) : (rest W)ᴴ = rest W := by simp [rest]

theorem rest_zero (W : Matrix I J ℂ) (hw : Wᴴ * W = 1) : rest W * W = 0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hw,Matrix.mul_one,sub_self]

theorem rest_trace (W : Matrix I J ℂ) (hw : Wᴴ * W = 1) (X : Matrix I I ℂ) :
    (rest W * X * (rest W)ᴴ).trace + (Wᴴ * X * W).trace = X.trace := by
  have r : (rest W)ᴴ * rest W = rest W := by
    rw [rest_adj]
    calc
      _ = rest W * (1-W * Wᴴ) := rfl
      _ = rest W := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,rest_zero W hw,
        Matrix.zero_mul,sub_zero]
  rw [trace_mul_cycle,trace_mul_cycle Wᴴ,r,rest,Matrix.sub_mul,Matrix.one_mul,trace_sub,sub_add_cancel]

omit [DecidableEq I] [DecidableEq O] [Fintype J] [DecidableEq J] in
theorem family_split (K : R → Matrix O I ℂ) (X : Matrix I I ℂ)
    (W : Matrix J O ℂ) :
    applyFamily (fun r => W * K r) X = W * applyFamily K X * Wᴴ := by
  simp only [applyFamily,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq O] [Fintype O] [DecidableEq I] [DecidableEq J] in
theorem family_embed (K : R → Matrix O I ℂ) (M : Matrix J J ℂ)
    (W : Matrix I J ℂ) :
    applyFamily (fun r => K r * W) M = applyFamily K (W * M * Wᴴ) := by
  simp only [applyFamily,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq O] [Fintype O] [DecidableEq I] in
theorem sandwich (hx : X.PosSemidef) (A B : Matrix O I ℂ) (e : A * X = B * X) :
    A * X * Aᴴ = B * X * Bᴴ := by
  have h := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul,hx.isHermitian.eq] at h
  rw [e,Matrix.mul_assoc,h,← Matrix.mul_assoc]

end FlagCompletion
