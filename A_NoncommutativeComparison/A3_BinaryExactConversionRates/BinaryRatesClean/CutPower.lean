import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert WindowBridge RegularBridge
open scoped MatrixOrder ComplexOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem mass_power_pull {A : Sq I} {B : Sq D} {V : Matrix D I ℂ}
    (ha : A.PosDef) (hb : B.PosDef) (h : V * A = B * V) (s : ℝ) :
    V * massPower A s = massPower B s * V := by
  obtain ⟨S,x,p,hx,ex⟩ := mass_spectrum ha
  obtain ⟨T,y,q,hy,ey⟩ := mass_spectrum hb
  rw [← ex,← ey] at h ⊢
  rw [mass_power p hx,mass_power q hy]
  exact eval_intertwine q p h (fun t => t ^ s)

theorem mass_cut {H F E : Type} [Fintype H] [Fintype F] [Fintype E]
    {R : E → Matrix I H ℂ} {P : Matrix I D ℂ} {J : Matrix H F ℂ}
    (hp : Pᴴ * P = 1) (e : ∀ l, R l * J * Jᴴ = P * Pᴴ * R l)
    (pd : (∑ l, R l * (R l)ᴴ).PosDef) (s : ℝ) :
    Pᴴ * massPower (∑ l, R l * (R l)ᴴ) s = massPower (colMass (cutColumn R P J)) s * Pᴴ := by
  refine mass_power_pull pd (cut_positive hp e pd) ?_ s
  have comm : (∑ l, R l * (R l)ᴴ) * (P * Pᴴ) = P * Pᴴ * (∑ l, R l * (R l)ᴴ) := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have h := congrArg Matrix.conjTranspose (e l)
    simp only [conjTranspose_mul,conjTranspose_conjTranspose] at h
    rw [Matrix.mul_assoc,← h,← Matrix.mul_assoc (P * Pᴴ),← e]
    simp only [Matrix.mul_assoc]
  rw [cut_mass hp e, Matrix.mul_assoc _ P Pᴴ, Matrix.mul_assoc,comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul]

end WordFixed
#print axioms WordFixed.mass_power_pull
#print axioms WordFixed.mass_cut
