import FlagSupport

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O R J L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype R] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
  {U : Matrix O O ℂ} {V : Matrix L L ℂ}

/-- A second row supported on the two isometries forces the complementary
output blocks to vanish on the projected first row. -/
theorem vanish (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (P : Matrix I J ℂ) (Q : Matrix O L ℂ) (hq : Qᴴ * Q = 1)
    (ker : ∀ v, Y *ᵥ v = 0 → (Pᴴ * X * P) *ᵥ v = 0)
    (K : R → Matrix O I ℂ) (y : applyFamily K (P * Y * Pᴴ) = Q * V * Qᴴ)
    (r : R) : rest Q * K r * P * Pᴴ * X = 0 := by
  have z : applyFamily (fun r => rest Q * (K r * P)) Y = 0 := by
    rw [family_split,family_embed,y,← Matrix.mul_assoc,← Matrix.mul_assoc,rest_zero Q hq]
    simp
  have h := family_zero hy (fun r => rest Q * (K r * P)) (by rw [z,trace_zero]) r
  have a := transfer (hx.conjTranspose_mul_mul_same P) hy ker _ h
  apply erase hx
  have b : rest Q * K r * P * Pᴴ * X * P = 0 := by
    simpa only [Matrix.mul_assoc] using a
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,b,Matrix.zero_mul]

theorem projected (hx : X.PosSemidef)
    (P : Matrix I J ℂ) (Q : Matrix O L ℂ) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (K : R → Matrix O I ℂ) (tp : ∑ r, (K r)ᴴ * K r = 1)
    (x : applyFamily K X = U) (mass : (Pᴴ * X * P).trace = (Qᴴ * U * Q).trace)
    (h : ∀ r, rest Q * K r * P * Pᴴ * X = 0) :
    applyFamily K (P * (Pᴴ * X * P) * Pᴴ) = Q * (Qᴴ * U * Q) * Qᴴ := by
  let T := rest P * X * (rest P)ᴴ
  have split : rest Q * applyFamily K T * (rest Q)ᴴ = rest Q * U * (rest Q)ᴴ := by
    rw [← x,← family_split,← family_split,show T = rest P * X * (rest P)ᴴ from rfl,← family_embed]
    apply Finset.sum_congr rfl
    intro r _
    apply sandwich hx
    dsimp only
    rw [show rest P = 1-P*Pᴴ from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      ← Matrix.mul_assoc (rest Q * K r) P,h r,sub_zero]
  have s := rest_trace Q hq (applyFamily K T)
  rw [split,family_trace K tp] at s
  have t := rest_trace P hp X
  have u := rest_trace Q hq U
  have a : U.trace = X.trace := x.symm ▸ family_trace K tp X
  have z : (applyFamily (fun r => Qᴴ * K r) T).trace = 0 := by
    rw [family_split,conjTranspose_conjTranspose]
    change T.trace + _ = _ at t
    rw [mass] at t
    rw [a] at u
    exact add_left_cancel (a := (rest Q * U * (rest Q)ᴴ).trace)
      (by rw [add_zero,s]; exact add_right_cancel (t.trans u.symm))
  have cut (r : R) : Qᴴ * K r * rest P * X = 0 := by
    have b := family_zero (hx.mul_mul_conjTranspose_same (rest P)) _ z r
    apply erase hx
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (Qᴴ * K r * rest P),
      Matrix.mul_assoc (Qᴴ * K r),← Matrix.mul_assoc (rest P),b,Matrix.zero_mul]
  have rhs : Q * (Qᴴ * U * Q) * Qᴴ = applyFamily (fun r => (Q * Qᴴ) * K r) X := by
    rw [family_split,x,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [rhs,show P * (Pᴴ * X * P) * Pᴴ = (P * Pᴴ) * X * (P * Pᴴ)ᴴ from by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc],
    ← family_embed]
  apply Finset.sum_congr rfl
  intro r _
  apply sandwich hx
  have l := h r
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,
    sub_eq_zero] at l
  have b := cut r
  rw [rest,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_eq_zero] at b
  have e := congrArg (fun M => Q * M) b
  simp only [Matrix.mul_assoc] at l e ⊢
  exact l.trans e.symm

theorem projection_channel (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (P : Matrix I J ℂ) (Q : Matrix O L ℂ) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (ker : ∀ v, Y *ᵥ v = 0 → (Pᴴ * X * P) *ᵥ v = 0)
    (h : CommonChannel X (P * Y * Pᴴ) U (Q * V * Qᴴ))
    (mass : (Pᴴ * X * P).trace = (Qᴴ * U * Q).trace)
    (i : L) : CommonChannel (Pᴴ * X * P) Y (Qᴴ * U * Q) V := by
  obtain ⟨R,f,K,tp,x,y⟩ := h
  have e := projected hx P Q hp hq K tp x mass (vanish hx hy P Q hq ker K y)
  exact channel_comp (embed_channel P hp _ _)
    (channel_comp ⟨R,f,K,tp,e,y⟩ (compress_channel Q hq i _ _))

end FlagCompletion
