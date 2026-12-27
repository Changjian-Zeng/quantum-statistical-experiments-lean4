import NcDimNu
import NcDecode

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory
variable {m g : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M ρ : ℝ}

scoped notation "TapeUnit" => (fun {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (Φ : CPMap I O) =>
  CPMap.mk (idx₁ := I) (idx₂ := O × Unit) (CPMap.krausLen Φ)
    (fun r => Matrix.of (fun y i => CPMap.kraus Φ r (Prod.fst y) i)))

theorem tape_unit_gram (Φ : CPMap I O) : (TapeUnit Φ).krausSum = Φ.krausSum := by
  ext i j
  simp only [CPMap.krausSum,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fintype.sum_unique,Matrix.of_apply]

theorem tape_unit_apply (Φ : CPMap I O) (A : Matrix I I ℂ) (o p : O) :
    (TapeUnit Φ).apply A (o,()) (p,()) = Φ.apply A o p := by
  simp only [CPMap.apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.of_apply]

theorem tape_block_diagonal (K : Matrix (Space m D I) (Space m D I) ℂ)
    (h : ∀ r : I, (BMat (fun w : Fin m → D => (w,r)))ᴴ *
      K * BMat (fun w : Fin m → D => (w,r)) = 1) (x : Space m D I) :
    K x x = 1 := by
  have he := congrArg (fun A => A x.1 x.1) (h x.2)
  simpa [Matrix.mul_apply,ite_mul,mul_ite] using he

theorem tape_degree (Φ : CPMap (Space m D I) (Fin m → D))
    (h : ∀ (r : I) (i : Fin Φ.krausLen), Φ.kraus i *
      BMat (fun w : Fin m → D => (w,r)) ∈ DimLow m D g) :
    KrausDegree g (TapeUnit Φ) := by
  intro i o r
  have he : DimBody ((TapeUnit Φ).kraus i) o r =
      Φ.kraus i * BMat (fun w : Fin m → D => (w,r)) := by
    ext y x
    simp [Matrix.mul_apply,mul_ite]
  rw [he]
  exact h r i

variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    {l : ℕ}

theorem dim_decode_degree (h : U) :
    KrausDegree l (TapeUnit (WideDecode Q m l h)) :=
  tape_degree _ (fun r i => (wide_decode_local h r i).dim_low r.1.property)

theorem dim_decode_norm (h : U) (i : Space m (U ⊕ Q) (Register m l Q)) :
    ((TapeUnit (WideDecode Q m l h)).krausSum i i).re ≤ 1 := by
  rw [tape_unit_gram,tape_block_diagonal _ (wide_decode_block h),Complex.one_re]

end NoncommutingTargetRates
