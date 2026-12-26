import QuantumCommon.WeightPhysical
import CatalystCenterPetz.StarAlgebraBlockDecomp

/-! The row commutant is the part of the mask commutant that also
commutes with a faithful reference row. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder
variable {N : ℕ} {σ : Type} {d : Fin N → ℝ}
    {X : σ → Matrix (Fin N) (Fin N) ℂ} {A B : Matrix (Fin N) (Fin N) ℂ}

/-- Commutation with all ratio components of all right quotients. -/
def maskCentral (d : Fin N → ℝ) (X : σ → Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i t, A * weightMask d (X i * (diagonal fun j => (d j : ℂ))⁻¹) t =
    weightMask d (X i * (diagonal fun j => (d j : ℂ))⁻¹) t * A

def rowComm (X : σ → Matrix (Fin N) (Fin N) ℂ) :
    Set (Matrix (Fin N) (Fin N) ℂ) :=
  {A | ∀ i, A * X i = X i * A}

theorem maskCentral.mul (hA : maskCentral d X A) (hB : maskCentral d X B) :
    maskCentral d X (A * B) := by
  intro i t
  exact Commute.mul_left (hA i t) (hB i t)

/-- Taking the adjoint reverses the ratio and multiplies by that ratio.
The formula holds at zero too, since the reference weights are positive. -/
theorem weight_mask_adjoint (hd : ∀ i, 0 < d i) (hb : B.IsHermitian) (t : ℝ) :
    let D := diagonal fun i => (d i : ℂ)
    (weightMask d (B * D⁻¹) t)ᴴ = (t : ℂ) • weightMask d (B * D⁻¹) t⁻¹ := by
  dsimp only
  rw [orbit_diag_inv _ (fun j => Complex.ofReal_ne_zero.mpr (hd j).ne')]
  ext i j
  have hiff : d i / d j = t⁻¹ ↔ d j / d i = t := by
    rw [← inv_div, _root_.inv_inj]
  have hreal : star (d i : ℂ) = (d i : ℂ) := by simp
  have hstar : star (B j i) = B i j := congrArg (fun M => M i j) hb.eq
  simp only [weightMask,conjTranspose_apply,Matrix.smul_apply,of_apply,
    mul_diagonal, smul_eq_mul, hiff]
  by_cases h : d j / d i = t
  · simp only [h,ite_true,star_mul',star_inv₀,hreal,hstar]
    rw [← h,Complex.ofReal_div]
    have hj := Complex.ofReal_ne_zero.mpr (hd j).ne'
    have hi := Complex.ofReal_ne_zero.mpr (hd i).ne'
    field_simp
  · simp [h]

theorem maskCentral.adjoint (hA : maskCentral d X A) (hd : ∀ i, 0 < d i)
    (hx : ∀ i, (X i).IsHermitian) : maskCentral d X Aᴴ := by
  intro i t
  let D := diagonal fun j => (d j : ℂ)
  have he : A * (weightMask d (X i * D⁻¹) t)ᴴ =
      (weightMask d (X i * D⁻¹) t)ᴴ * A := by
    rw [weight_mask_adjoint hd (hx i) t, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun M => (t : ℂ) • M) (hA i t⁻¹)
  simpa only [D,conjTranspose_mul,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose he.symm

theorem rowComm_subalg (hx : ∀ i, (X i).IsHermitian) :
    IsUnitalStarSubalg (rowComm X) where
  zero_mem := fun i => by rw [Matrix.zero_mul, Matrix.mul_zero]
  one_mem := fun i => by rw [Matrix.one_mul, Matrix.mul_one]
  add_mem := fun hA hB i => by rw [Matrix.add_mul,Matrix.mul_add,hA i,hB i]
  sub_mem := fun hA hB i => by rw [Matrix.sub_mul,Matrix.mul_sub,hA i,hB i]
  smul_mem := fun c {_} hA i => by rw [Matrix.smul_mul,Matrix.mul_smul,hA i]
  mul_mem := fun hA hB i => Commute.mul_left (hA i) (hB i)
  star_mem := fun hA i => by
    simpa only [conjTranspose_mul,(hx i).eq] using congrArg Matrix.conjTranspose (hA i).symm

/-- A finite sum of all the masks reconstructs the matrix. -/
theorem weight_mask_sum (d : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℂ) :
    (∑ t ∈ Finset.univ.image (fun z : Fin N × Fin N => d z.1 / d z.2),
      weightMask d B t) = B := by
  ext i j
  have hi : d i / d j ∈ Finset.univ.image (fun z : Fin N × Fin N => d z.1 / d z.2) :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  simp only [Matrix.sum_apply,weightMask,Matrix.of_apply,Finset.sum_ite_eq,hi,ite_true]

theorem rowComm_iff_maskCentral (hd : ∀ i, 0 < d i)
    (a : σ) (ha : X a = diagonal (fun i => (d i : ℂ))) :
    A ∈ rowComm X ↔ A * diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => (d i : ℂ)) * A ∧ maskCentral d X A := by
  let D := diagonal fun i => (d i : ℂ)
  have hpos : D.PosDef := Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hd i,rfl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det D).mp hpos.isUnit
  have hv := Matrix.nonsing_inv_mul D hdet
  have hw := Matrix.mul_nonsing_inv D hdet
  constructor
  · intro h
    have hD : Commute A D := by
      change A * D = D * A
      rw [show D = X a from ha.symm]
      exact h a
    have hI : Commute A D⁻¹ := by
      change A * D⁻¹ = D⁻¹ * A
      calc
        _ = D⁻¹ * (D * A) * D⁻¹ := by rw [← Matrix.mul_assoc D⁻¹, hv, Matrix.one_mul]
        _ = _ := by rw [← hD.eq, Matrix.mul_assoc D⁻¹, Matrix.mul_assoc A,
          hw, Matrix.mul_one]
    refine ⟨hD,?_⟩
    intro i t
    let Q := X i * D⁻¹
    let M := fun s : ℕ => D^s * Q * (D⁻¹)^s
    let c := fun j l => ((d j / d l : ℝ) : ℂ)
    have hm (s : ℕ) (j l : Fin N) : M s j l = c j l ^ s * Q j l := by
      unfold M c D
      rw [orbit_diag_inv _ (fun u => Complex.ofReal_ne_zero.mpr (hd u).ne'),
        diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, Complex.ofReal_div,
        div_eq_mul_inv, mul_pow]
      simp only [Pi.pow_apply]
      ring
    have hc (s : ℕ) : A * M s = M s * A :=
      ((hD.pow_right s).mul_right (Commute.mul_right (h i) hI)).mul_right (hI.pow_right s)
    have he := orbit_frequency_commute c (t : ℂ) M hm hc
    simpa only [c,Complex.ofReal_inj,Q,D,weightMask] using he
  · rintro ⟨hD,hc⟩ i
    have he : Commute A (X i * D⁻¹) := by
      change A * (X i * D⁻¹) = (X i * D⁻¹) * A
      rw [← weight_mask_sum d (X i * D⁻¹),Matrix.mul_sum,Matrix.sum_mul]
      exact Finset.sum_congr rfl fun t _ => hc i t
    have hx : Commute A (X i * D⁻¹ * D) := he.mul_right hD
    rwa [Matrix.mul_assoc,hv,Matrix.mul_one] at hx

end QuantumCommon
