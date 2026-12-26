import QuantumCommon.WeightRank
import QuantumCommon.WeightPositive
import QuantumCommon.WeightPhysical
import QuantumCommon.WeightInduction
import QuantumCommon.OrbitPhysicalProd

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {n k : ℕ}

omit [Fintype ι] [Fintype τ] in
theorem product_weight_diag (p : ι → ℝ) (d : τ → ℝ) (n : ℕ) :
    tensorPowerMat (diagonal fun i => (p i : ℂ)) n ⊗ₖ
      (diagonal fun j => (d j : ℂ)) =
    diagonal (fun x => (letterWeights p d n x : ℂ)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases he : x = y
  · subst y
    by_cases hj : i = j
    · subst j; simp [tensorPowerMat_apply,letterWeights]
    · simp [diagonal_apply_ne _ hj, diagonal_apply_ne _ (show (x,i) ≠ (x,j) by simp [hj])]
  · have hz : tensorPowerMat (diagonal fun i => (p i : ℂ)) n x y = 0 := by
      obtain ⟨a,ha⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ a) (diagonal_apply_ne _ ha)
    simp [hz,diagonal_apply_ne _ (show (x,i) ≠ (y,j) by simp [he])]

theorem weight_diagonal_rank [Nonempty τ]
    {p : ι → ℝ} {d : τ → ℝ} (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (X : σ → Matrix ι ι ℂ) (D : σ → Matrix τ τ ℂ) (a b : σ)
    (ha : X a = diagonal (fun i => (p i : ℂ)))
    (hda : D a = diagonal (fun i => (d i : ℂ)))
    (hb : (X b).PosSemidef) (hdb : (D b).PosDef)
    (hne : X a * X b ≠ X b * X a)
    (h : RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n+1 ≤ k := by
  let Y := fun i => tensorPowerMat (X i) n ⊗ₖ D i
  have he : Y a = diagonal fun i => (letterWeights p d n i : ℂ) := by
    unfold Y
    rw [ha,hda,product_weight_diag]
  rw [ha] at hne
  obtain ⟨r,hm,hr⟩ := weight_max_noncommuting hp hb hne
  obtain ⟨R,hm'⟩ := weight_max_exists hd hdb
  obtain ⟨h1,h2⟩ := word_profile hp hd hb hdb hr hm hm' n
  have hg := letterWeights_pos hp hd n
  obtain ⟨h3,h4⟩ := weight_scale hg h1 h2
  obtain ⟨_,L,hu,hk,hc⟩ := rankExact_weight Y a b hg he h
  rw [he] at hc
  exact weight_rank hg hr h3 h4 L hu hk hc

theorem weight_rotate_noncommuting {P Q V : Matrix ι ι ℂ}
    (hv : Vᴴ * V = 1) (hne : P * Q ≠ Q * P) :
    Vᴴ * P * V * (Vᴴ * Q * V) ≠ Vᴴ * Q * V * (Vᴴ * P * V) := by
  have hu : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  intro h
  have hh := congrArg (fun Z => V * Z * Vᴴ) h
  apply hne
  simp only [mul_assoc] at hh
  simpa only [← mul_assoc,hu,one_mul,mul_one] using hh

/-- Arbitrary dimension, no simplicity assumption on either spectrum. -/
theorem weight_product_rank [Nonempty τ] (X : σ → Matrix ι ι ℂ)
    (D : σ → Matrix τ τ ℂ) (a b : σ)
    (ha : (X a).PosDef) (hb : (X b).PosSemidef) (hne : X a * X b ≠ X b * X a)
    (hda : (D a).PosDef) (hdb : (D b).PosDef)
    (h : RankExact k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) n ⊗ₖ D i)) : n+1 ≤ k := by
  obtain ⟨p,U,hu,he,hp,_⟩ := orbit_aux_diag ha ha
  obtain ⟨d,V,hv,hf,hd,hvb⟩ := orbit_aux_diag hda hdb
  have hut : (tensorPowerMat U n)ᴴ * tensorPowerMat U n = 1 := by
    rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,hu,tensorPowerMat_one]
  apply weight_diagonal_rank hp hd (fun i => Uᴴ * X i * U) (fun i => Vᴴ * D i * V)
    a b he hf (hb.conjTranspose_mul_mul_same U) hvb (weight_rotate_noncommuting hu hne)
  simpa only [tensorPowerMat_conjTranspose,tensorPowerMat_mul] using
    rankExact_prod_unitary (fun i => tensorPowerMat (X i) n) D _ _ hut hv h

end QuantumCommon
