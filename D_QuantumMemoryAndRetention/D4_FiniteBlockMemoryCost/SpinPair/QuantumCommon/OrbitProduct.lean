import QuantumCommon.OrbitDiagonal
import QuantumCommon.OrbitPhysicalProd
import QuantumCommon.OrbitSpanProd
import QuantumCommon.OrbitFreqProd

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n k : ℕ}

omit [DecidableEq τ] in
theorem orbit_product_vector {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)
    (B : Matrix τ τ ℂ) (x : ι → ℂ) (v : τ → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun z => x z.1 * v z.2) =
      fun z => (A *ᵥ x) z.1 * (B *ᵥ v) z.2 := by
  funext z
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem orbit_aux_entry (d : τ → ℝ) (hd : ∀ i, 0 < d i)
    (S : Matrix τ τ ℂ) (t : ℕ) (a b : τ) :
    let D := diagonal (fun i => (d i : ℂ))
    (D^t * S * (D⁻¹)^t) a b = (↑(d a / d b) : ℂ)^t * S a b := by
  dsimp only
  rw [orbit_diag_inv _ (fun i => Complex.ofReal_ne_zero.mpr (hd i).ne'),
    diagonal_pow,diagonal_pow,mul_diagonal,diagonal_mul,
    Complex.ofReal_div,div_eq_mul_inv,mul_pow]
  simp only [Pi.pow_apply]
  ring

/-- Resonances of the auxiliary are allowed. Its factor in each orbit
vector may change with time, but may not vanish. -/
theorem qubit_orbit_prod_lower [Nonempty τ] {p : Fin 2 → ℝ}
    (hp : 0 < p 1) (hlt : p 1 < p 0)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (h01 : Q 0 1 ≠ 0) (hc : ∀ i, Q i 0 ≠ 0)
    {d : τ → ℝ} (hd : ∀ i, 0 < d i) (B : Matrix τ τ ℂ)
    (hb : B.PosDef) (ha : (diagonal fun i => (d i : ℂ)).PosDef)
    {κ : Type} [Fintype κ]
    (L : κ → Matrix ((Fin n → Fin 2) × τ) ((Fin n → Fin 2) × τ) ℂ)
    (hu : ∑ j, L j * (L j)ᴴ = 1) (hr : ∀ j, (L j).rank ≤ k)
    (hcomm : ∀ j (t : ℕ),
      let D := tensorPowerMat (orbitDiag p) n
      let A := diagonal fun i => (d i : ℂ)
      let M := D^t * (tensorPowerMat Q n * D⁻¹) * (D⁻¹)^t
      let N := A^t * (B * A⁻¹) * (A⁻¹)^t
      (M ⊗ₖ N) * L j = L j * (M ⊗ₖ N)) : n+1 ≤ k := by
  have hpos : ∀ i, 0 < p i := by
    intro i
    fin_cases i
    · exact hp.trans hlt
    · exact hp
  let D := tensorPowerMat (orbitDiag p) n
  let A := diagonal fun i => (d i : ℂ)
  let R := tensorPowerMat Q n * D⁻¹
  let S := B * A⁻¹
  let M := fun t : ℕ => D^t * R * (D⁻¹)^t
  let N := fun t : ℕ => A^t * S * (A⁻¹)^t
  have he : R (fun _ => 0) (fun _ => 1) ≠ 0 := by
    unfold R D
    rw [orbit_column hpos]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
      div_ne_zero h01 (Complex.ofReal_ne_zero.mpr hp.ne')
  have hs : S ≠ 0 := (hb.isUnit.mul ha.inv.isUnit).ne_zero
  have hm : ∀ t x y a b, (M t ⊗ₖ N t) (x,a) (y,b) =
      (↑((∏ i, p (x i) / p (y i)) * (d a / d b)) : ℂ)^t * (R x y * S a b) := by
    intro t x y a b
    change M t x y * N t a b = _
    have hm' : M t x y = _ := orbit_ratio_entry hpos Q t x y
    have hn' : N t a b = _ := orbit_aux_entry d hd S t a b
    rw [hm',hn',Complex.ofReal_mul,mul_pow]
    unfold R D
    ring
  obtain ⟨T,ht,hT⟩ := orbit_extreme_prod_commute hp hlt hd (fun t => M t ⊗ₖ N t) hm he hs
  obtain ⟨j,v,hv,hj⟩ := orbit_prod_branch L (fun _ => 0) (fun _ => 1) ht hu
    (fun j => hT _ fun t => (hcomm j t).symm)
  let w := fun i => Q i 0 / (p 0 : ℂ)
  have hz := Complex.ofReal_ne_zero.mpr (hpos 0).ne'
  have hw (i) : w i ≠ 0 := div_ne_zero (hc _) hz
  let g := fun t : Fin (n+1) => N t.val *ᵥ v
  have hg (t : Fin (n+1)) : g t ≠ 0 := by
    intro heq
    apply hv
    apply orbit_aux_injective ha hb t.val
    rw [mulVec_zero]
    exact heq
  apply le_trans _ (hr j)
  rw [← Fintype.card_fin (n+1)]
  apply orbit_prod_rank (orbit_word_independent n hp hlt hw) hg
  intro t
  have h := hj (M t.val ⊗ₖ N t.val) (hcomm j t.val).symm
  have heq := orbit_first_vector hpos Q n t.val
  change M t.val *ᵥ Pi.single (fun _ => 0) 1 = _ at heq
  rw [orbit_product_vector,heq] at h
  have h0 : ((p 0 : ℂ)^t.val)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))
  have hz' := (LinearMap.range (L j).mulVecLin).smul_mem (((p 0 : ℂ)^t.val)⁻¹ ^ n)⁻¹ h
  convert hz' using 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rfl

end QuantumCommon
