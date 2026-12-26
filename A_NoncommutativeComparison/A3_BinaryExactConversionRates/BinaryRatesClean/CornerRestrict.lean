import RegularPair

noncomputable section
namespace RegularBridge
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I H D F E : Type} [Fintype I] [Fintype H] [Fintype D] [Fintype F] [Fintype E]
    [DecidableEq H] [DecidableEq D] [DecidableEq F]
    {P : Matrix I D ℂ} {J : Matrix H F ℂ} {W : E → Matrix I H ℂ}

def cutColumn (W : E → Matrix I H ℂ) (P : Matrix I D ℂ) (J : Matrix H F ℂ) (l : E) :=
  Pᴴ * W l * J

omit [Fintype E] [DecidableEq H] [DecidableEq D] in
theorem cut_forward (hj : Jᴴ*J = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) (l : E) :
    P * cutColumn W P J l = W l * J := by
  rw [cutColumn,← Matrix.mul_assoc,← Matrix.mul_assoc,← e,Matrix.mul_assoc _ Jᴴ J,
    hj,Matrix.mul_one]

omit [Fintype E] [DecidableEq H] [DecidableEq F] in
theorem cut_back (hp : Pᴴ*P = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) (l : E) :
    cutColumn W P J l * Jᴴ = Pᴴ * W l := by
  rw [cutColumn,Matrix.mul_assoc Pᴴ,Matrix.mul_assoc Pᴴ,e,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hp,Matrix.one_mul]

omit [DecidableEq D] in
theorem cut_gram (hj : Jᴴ*J = 1) (hw : ∑ l, (W l)ᴴ * W l = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) :
    ∑ l, (cutColumn W P J l)ᴴ * cutColumn W P J l = 1 := by
  have f (l : E) : (cutColumn W P J l)ᴴ = Jᴴ * (W l)ᴴ * P := by
    rw [cutColumn,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have a (l : E) : (cutColumn W P J l)ᴴ * cutColumn W P J l = Jᴴ * ((W l)ᴴ * W l) * J := by
    rw [f,Matrix.mul_assoc _ P,cut_forward hj e]
    simp only [Matrix.mul_assoc]
  simp only [a,← Matrix.sum_mul,← Matrix.mul_sum,hw,Matrix.mul_one,hj]

omit [DecidableEq H] [DecidableEq F] in
theorem cut_mass (hp : Pᴴ*P = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) :
    ∑ l, cutColumn W P J l * (cutColumn W P J l)ᴴ = Pᴴ * (∑ l, W l * (W l)ᴴ) * P := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have f : (cutColumn W P J l)ᴴ = Jᴴ * ((W l)ᴴ * P) := by
    rw [cutColumn,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [f,← Matrix.mul_assoc,cut_back hp e]
  simp only [Matrix.mul_assoc]

omit [Fintype E] [DecidableEq H] in
theorem cut_intertwine (hp : Pᴴ*P = 1) (hj : Jᴴ*J = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) {Q : Sq H} {Y : Sq I}
    (act : ∀ l, W l * Q = Y * W l) (l : E) :
    cutColumn W P J l * (Jᴴ*Q*J) = (Pᴴ*Y*P) * cutColumn W P J l := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cut_back hp e,Matrix.mul_assoc Pᴴ,
    act,Matrix.mul_assoc _ P,cut_forward hj e]
  simp only [Matrix.mul_assoc]

omit [DecidableEq H] [DecidableEq F] in
theorem cut_positive (hp : Pᴴ*P = 1)
    (e : ∀ l, W l*J*Jᴴ = P*Pᴴ*W l) (pd : (∑ l, W l * (W l)ᴴ).PosDef) :
    (∑ l, cutColumn W P J l * (cutColumn W P J l)ᴴ).PosDef := by
  rw [cut_mass hp e]
  apply pd.conjTranspose_mul_mul_same
  intro a b eq
  have f := congrArg (fun v => Pᴴ *ᵥ v) eq
  simpa only [mulVec_mulVec,hp,one_mulVec] using f

end RegularBridge
#print axioms RegularBridge.cutColumn
#print axioms RegularBridge.cut_forward
#print axioms RegularBridge.cut_back
#print axioms RegularBridge.cut_gram
#print axioms RegularBridge.cut_mass
#print axioms RegularBridge.cut_intertwine
#print axioms RegularBridge.cut_positive
