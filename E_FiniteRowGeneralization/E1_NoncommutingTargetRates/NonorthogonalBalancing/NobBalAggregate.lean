import NobBalPair

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {X Y P J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype P] [Fintype J] [Nonempty P] [Nonempty J] {C I : J → Type}
  [∀ j, Fintype (C j)] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

omit [Nonempty P] [Fintype X] [DecidableEq X] in
theorem bal_diag_count (D : P → Sq X) :
    (∑ p, ∑ q, (D p + D q)) = (2 * Fintype.card P : ℂ) • (∑ p, D p) := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,← Finset.smul_sum,
    ← two_smul ℕ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_ofNat]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem bal_pair_scale {B : Type} [Fintype B] (K L : B → Matrix Y X ℂ) (A : Sq B)
    (r : ℂ) : balPair K L (r • A) = r • balPair K L A := by
  simp only [balPair, Matrix.smul_apply, smul_eq_mul,Finset.smul_sum,smul_smul]

theorem bal_aggregate (S : Submodule ℂ (Matrix Y X ℂ))
    (Z : P → ∀ j, C j → I j → Matrix Y X ℂ) (H : P → P → ∀ j, Sq (I j))
    (hZ : ∀ p j c u, Z p j c u ∈ S)
    (hH : ∀ p q j, (Fintype.card P:ℝ) * Fintype.card J * ‖H p q j‖ ≤ 1)
    (D M : Sq X) (hd : Dᴴ = D) (hm : Mᴴ = M)
    (hg : (∑ p, ∑ j, ∑ c, ∑ u, (Z p j c u)ᴴ * Z p j c u) =
       (Fintype.card J : ℂ) • M)
    (he : (∑ p, ∑ q, ∑ j, ∑ c, balPair (Z p j c) (Z q j c) (H p q j)) = D - M) :
    balCone S D := by
  let r := (Fintype.card P:ℝ) * Fintype.card J
  have hr : 0 < r := by unfold r; positivity
  let A (p : P) := ∑ j, ∑ c, ∑ u, (Z p j c u)ᴴ * Z p j c u
  let B (p q : P) := ∑ j, ∑ c, balPair (Z p j c) (Z q j c) (H p q j)
  have hs (p q : P) : balCone S (A p + A q + ((r:ℂ) • B p q + ((r:ℂ) • B p q)ᴴ)) := by
    unfold A B
    simp only [Matrix.conjTranspose_sum, Finset.smul_sum,← Finset.sum_add_distrib]
    apply bal_sum
    intro j
    apply bal_sum
    intro c
    have h : ‖(r:ℂ) • H p q j‖ ≤ 1 := by
      rw [norm_smul,Complex.norm_of_nonneg hr.le]
      exact hH p q j
    have h' := bal_pair_effect S (Z p j c) (Z q j c) (hZ p j c) (hZ q j c) _ h
    rw [bal_pair_scale] at h'
    simpa only [Finset.sum_add_distrib] using h'
  have hx := bal_sum (fun p => bal_sum (hs p))
  have hz : (∑ p, ∑ q, (A p + A q + ((r:ℂ) • B p q + ((r:ℂ) • B p q)ᴴ))) =
      ((2*r:ℝ):ℂ) • D := by
    calc
      _ = (∑ p, ∑ q, (A p + A q)) +
            ((r:ℂ) • (∑ p, ∑ q, B p q) + ((r:ℂ) • (∑ p, ∑ q, B p q))ᴴ) := by
        simp only [Finset.sum_add_distrib,Matrix.conjTranspose_sum,Finset.smul_sum]
      _ = _ := by
        rw [bal_diag_count, show ∑ p, A p = _ from hg, show ∑ p, ∑ q, B p q = _ from he,
          conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,conjTranspose_sub,hd,hm]
        simp only [r,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
        module
  rw [hz] at hx
  have h := bal_scale hx (inv_nonneg.mpr (show 0 ≤ 2*r by positivity))
  rwa [Complex.ofReal_inv,inv_smul_smul₀ (by exact_mod_cast (show 2*r ≠ 0 by positivity))] at h

end NonorthogonalBalancing
