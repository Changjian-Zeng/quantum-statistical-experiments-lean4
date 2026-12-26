import ZeroInterDuality.SymmetricCompression
import QuantumSpectral.Basic

/-! Counting nonzero orthogonal projections by joint types of pairs of words. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped ComplexOrder MatrixOrder

theorem sym_count {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Mat (Fin (d^n))) (hp : ∀ i, Proj (P i)) (ne : ∀ i, P i ≠ 0)
    (op : ∀ i j, i ≠ j → P i * P j = 0) (mem : ∀ i, P i ∈ symSubalg d n) :
    Fintype.card α ≤ (n+1)^(d^2) := by
  classical
  let H := (Fin d × Fin d) → Fin (n+1)
  let tag (p q : Fin (d^n)) : H := jointType (tupleEquivPow d n p) (tupleEquivPow d n q)
  let value (i : α) (t : H) : ℂ :=
    if e : ∃ p q, tag p q = t then P i e.choose e.choose_spec.choose else 0
  have entry (i : α) (p q : Fin (d^n)) : value i (tag p q) = P i p q := by
    have e : ∃ x y, tag x y = tag p q := ⟨p,q,rfl⟩
    simp only [value,e,↓reduceDIte]
    have eq := symSubalg_eq_of_jointType_eq (mem i) e.choose_spec.choose_spec
    simpa only [Equiv.symm_apply_apply] using eq
  have independent : LinearIndependent ℂ value := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have vanish : (∑ j, g j • P j) = 0 := by
      ext p q
      have zero := congrFun hg (tag p q)
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, entry,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply] using zero
    have row := congrArg (fun M => P i * M) vanish
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_zero] at row
    rw [Finset.sum_eq_single i] at row
    · rw [(hp i).2] at row
      exact (smul_eq_zero.mp row).resolve_right (ne i)
    · intro j _ hij
      rw [op i j hij.symm, smul_zero]
    · simp
  have count := independent.fintype_card_le_finrank
  rw [Module.finrank_pi (R := ℂ)] at count
  simpa only [H, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_two] using count

private theorem tensor_positive {a b : ℕ} {A : Mat (Fin a)} {B : Mat (Fin b)}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (matTensor A B).PosSemidef := by
  obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [Matrix.star_eq_conjTranspose] at hu hv
  rw [hu, hv, ← matTensor_mul, ← matTensor_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem iid_positive {d : ℕ} {A : Mat (Fin d)} (ha : A.PosSemidef) (n : ℕ) :
    (matTensorPow A n).PosSemidef := by
  induction n with
  | zero => exact Matrix.PosSemidef.one
  | succ n ih => exact tensor_positive ih ha

theorem sum_iid {d : ℕ} {I : Type} [Fintype I] (A : I → Mat (Fin d))
    (ha : ∀ i, (A i).PosSemidef) (n : ℕ) :
    (∑ i, matTensorPow (A i) n).PosSemidef ∧
    (∑ i, matTensorPow (A i) n) ∈ symSubalg d n := by
  exact ⟨Matrix.posSemidef_sum _ (fun i _ => iid_positive (ha i) n),
    (isUnitalStarSubalg_symSubalg d n).sum_mem _ _ (fun i _ => matTensorPow_mem_symSubalg _ n)⟩

end QuantumSpectral
