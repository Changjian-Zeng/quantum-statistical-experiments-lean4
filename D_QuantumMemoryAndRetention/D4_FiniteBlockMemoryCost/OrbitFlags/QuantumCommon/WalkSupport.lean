import QuantumCommon.PairedBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- The suffixes are prefixes in order of application. -/
def walkMat {ι : Type} [Fintype ι] [DecidableEq ι] (X : σ → Matrix ι ι ℂ) (s : List σ) :=
  (s.map X).prod

def walkGram (X : σ → Matrix (Fin d) (Fin d) ℂ) (s : List σ) :=
  (walkMat X s)ᴴ * walkMat X s

def walkSuffix (X : σ → Matrix (Fin d) (Fin d) ℂ) (w : List σ)
    (s : {t : List σ // t <:+ w}) := walkGram X s.val

theorem walk_joint (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (D : σ → Matrix (Fin a) (Fin a) ℂ) (s : List σ) :
    walkMat (fun i => X i ⊗ₖ D i) s = walkMat X s ⊗ₖ walkMat D s := by
  induction s with
  | nil => simp [walkMat]
  | cons i s ih =>
    simp only [walkMat,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih, ← mul_kronecker_mul]

theorem walk_gram_commute (hk : K.IsHermitian)
    (h : ∀ i, K * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * K) (s : List σ) :
    K * (walkGram X s ⊗ₖ walkGram D s) = (walkGram X s ⊗ₖ walkGram D s) * K := by
  have hh : ∀ l : List σ, Commute K (walkMat X l ⊗ₖ walkMat D l) := by
    intro l
    rw [← walk_joint]
    induction l with
    | nil => exact Commute.one_right _
    | cons i l ih => exact Commute.mul_right (h i) ih
  have ht := congrArg Matrix.conjTranspose (hh s).eq.symm
  rw [conjTranspose_mul,conjTranspose_mul,hk.eq] at ht
  unfold walkGram
  rw [mul_kronecker_mul, ← conjTranspose_kronecker]
  exact Commute.mul_right ht (hh s)

theorem walk_unit (hx : ∀ i, (X i).PosDef) (l : List σ) : IsUnit (walkMat X l) := by
  induction l with
  | nil => exact isUnit_one
  | cons i l ih => exact (hx i).isUnit.mul ih

theorem walk_gram_pd (hx : ∀ i, (X i).PosDef) (l : List σ) : (walkGram X l).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_mul_same
    (Matrix.PosDef.one (n := Fin d) (R := ℂ)) (Matrix.mulVec_injective_of_isUnit (walk_unit hx l))
  simpa [walkGram] using h

/-- Coordinates for the row space of a nonzero product, including ties
at any positive singular value. -/
theorem walk_initial {B : Matrix (Fin a) (Fin a) ℂ} (hb : B ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ V : Matrix (Fin a) (Fin m) ℂ,
    Vᴴ * V = 1 ∧ (Vᴴ * (Bᴴ * B) * V).PosDef ∧
    (V * Vᴴ) * (Bᴴ * B) = Bᴴ * B ∧ ∃ H, (Bᴴ * B) * H = V * Vᴴ := by
  let A := Bᴴ * B
  have ha : A ≠ 0 := fun h => hb (Matrix.conjTranspose_mul_self_eq_zero.mp h)
  obtain ⟨m,hm,_,V,hv,he,hp⟩ := corner_common_support (fun _ : Unit => A)
    (fun _ => posSemidef_conjTranspose_mul_self B) (by simpa using ha)
  simp only [Fintype.sum_unique] at hp
  let M := Vᴴ * A * V
  have hu : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have hf : A = V * M * Vᴴ := he ()
  refine ⟨m,hm,V,hv,hp,?_,V * M⁻¹ * Vᴴ,?_⟩
  · change V * Vᴴ * A = A
    conv_lhs => rw [hf]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ,hv,Matrix.mul_one,hf]
  · change A * _ = _
    conv_lhs => rw [hf]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,← Matrix.mul_assoc M M⁻¹,hu,Matrix.one_mul]

theorem walk_suffix_pd {m : ℕ} {V : Matrix (Fin a) (Fin m) ℂ}
    {w : List σ} (h : (Vᴴ * walkGram D w * V).PosDef)
    (s : {t : List σ // t <:+ w}) : (Vᴴ * walkSuffix D w s * V).PosDef := by
  have hA {l : List σ} :
      Vᴴ * walkGram D l * V = (walkMat D l * V)ᴴ * (walkMat D l * V) := by
    simp only [walkGram,conjTranspose_mul,Matrix.mul_assoc]
  unfold walkSuffix
  rw [hA]
  have hi : Function.Injective (walkMat D s.val * V).mulVec := by
    intro x y he
    apply Matrix.mulVec_injective_of_isUnit h.isUnit
    obtain ⟨l,hl⟩ := s.property
    have hh : walkMat D w = walkMat D l * walkMat D s.val := by
      exact (congrArg (walkMat D) hl.symm).trans (by simp [walkMat])
    rw [hA,hh,Matrix.mul_assoc]
    simp only [← mulVec_mulVec] at he ⊢
    rw [he]
  have hh := Matrix.PosDef.conjTranspose_mul_mul_same
    (Matrix.PosDef.one (n := Fin a) (R := ℂ)) hi
  simpa using hh

end QuantumCommon
