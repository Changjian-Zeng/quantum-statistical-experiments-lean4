import QuantumSpectral.BodyTangent
import Mathlib.Data.Sym.Card

/-! A polynomial family of actual representatives for tensor powers in a fixed basis. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {m : ℕ}

private theorem power_counts (n : ℕ) :
    ∃ k : Fin (m^n) → Sym (Fin m) n, ∀ d : Fin m → ℝ,
      matTensorPow (diagonal (fun i => (d i : ℂ))) n =
        diagonal (fun i => ((∏ j, (d j) ^ ((k i : Multiset (Fin m)).count j) : ℝ) : ℂ)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Sym.nil,fun d => ?_⟩
    simp only [Sym.coe_nil,Multiset.count_zero,pow_zero,Finset.prod_const_one,Complex.ofReal_one]
    exact Matrix.diagonal_one.symm
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    let e : Fin (m^n * m) → Fin (m^n) × Fin m := finProdFinEquiv.symm
    let count (i : Fin (m^n * m)) := Sym.cons (e i).2 (k (e i).1)
    refine ⟨count,fun d => ?_⟩
    rw [matTensorPow,hk,matTensor_diagonal]
    congr 1
    funext i
    simp only [count,Sym.coe_cons,Multiset.count_cons,pow_add,Finset.prod_mul_distrib]
    have h : (∏ j, (d j) ^ (if j = (e i).2 then 1 else 0 : ℕ)) = d (e i).2 := by
      rw [Finset.prod_eq_single (e i).2]
      · simp
      · intro j _ h; simp [h]
      · simp
    rw [h,Complex.ofReal_mul]

private theorem basis_coordinates {S : Set (Space m)} (U : Space m) (hu : Uᴴ * U = 1)
    (h : ∀ X ∈ S, ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    ∃ a : Space m → Fin m → ℝ, (∀ i, Continuous fun X => a X i) ∧
      ∀ X ∈ S, (∀ i, 0 ≤ a X i) ∧ X = U * diagonal (fun i => (a X i : ℂ)) * Uᴴ := by
  refine ⟨fun X i => ((Uᴴ * X * U) i i).re,?_,?_⟩
  · intro i
    fun_prop
  intro X hX
  obtain ⟨d,hd,hD⟩ := h X hX
  have eq : Uᴴ * X * U = diagonal (fun i => (d i : ℂ)) := by
    rw [hD,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,hu,Matrix.mul_one]
  simpa only [eq,diagonal_apply_eq,Complex.ofReal_re] using And.intro hd hD

/-- Any finite list of exponent vectors covering all multiplicity patterns
gives a family of actual members dominating all tensor powers in this basis. -/
theorem uniform_monomials {I : Type} [Fintype I] {S : Set (Space m)} (hs : IsCompact S) (hne : S.Nonempty)
    (U : Space m) (hu : Uᴴ * U = 1)
    (h : ∀ X ∈ S, ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (n : ℕ)
    (v : I → Fin m → ℕ) (full : ∀ z : Sym (Fin m) n, ∃ c, ∀ j,
      v c j = (z : Multiset (Fin m)).count j) :
    ∃ f : I → ↥S, ∀ X ∈ S,
      matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n := by
  classical
  obtain ⟨a,ca,ha⟩ := basis_coordinates U hu h
  obtain ⟨k,hk⟩ := power_counts (m := m) n
  choose e he using full
  let w (c : I) (X : Space m) := ∏ j, (a X j) ^ v c j
  have pos (c) (X) (hX : X ∈ S) : 0 ≤ w c X :=
    Finset.prod_nonneg fun i _ => pow_nonneg ((ha X hX).1 i) _
  have mx (c) : ∃ Z : ↥S, ∀ X ∈ S, w c X ≤ w c Z.val := by
    have cw : Continuous (w c) := by
      exact continuous_finsetProd _ fun i _ => (ca i).pow _
    obtain ⟨Y,hY,u⟩ := hs.exists_isMaxOn hne cw.continuousOn
    exact ⟨⟨Y,hY⟩,fun _ hX => u hX⟩
  choose f hf using mx
  let D (X : Space m) : Space (m^n) := diagonal (fun i => (w (e (k i)) X : ℂ))
  let V := matTensorPow U n
  have eq (X) (hX : X ∈ S) : matTensorPow X n = V * D X * Vᴴ := by
    unfold V
    conv_lhs => rw [(ha X hX).2]
    rw [word_adj,word_mul,word_mul,hk]
    simp only [D,w,he]
  refine ⟨f,fun X hX => ?_⟩
  rw [eq X hX]
  simp_rw [fun i => eq (f i).val (f i).property]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  apply rotate_le
  have sm : (∑ c, D (f c).val) =
      diagonal (fun i => ((∑ c, w (e (k i)) (f c).val : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · simp [D,Matrix.sum_apply,hij]
    · simp [D,Matrix.sum_apply,Matrix.diagonal_apply_ne _ hij]
  rw [sm,Matrix.le_iff]
  unfold D
  rw [diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  change 0 ≤ ((∑ c, w (e (k i)) (f c).val : ℝ) : ℂ) - (w (e (k i)) X : ℂ)
  rw [← Complex.ofReal_sub,Complex.zero_le_real,sub_nonneg]
  exact (hf (e (k i)) X hX).trans (Finset.single_le_sum
    (f := fun c => w (e (k i)) (f c).val)
    (fun c _ => pos (e (k i)) _ (f c).property) (Finset.mem_univ (e (k i))))

/-- For each tensor length select one actual member of the compact family per
count vector. Their sum dominates every tensor power. The basis is fixed on
this side only; no strict positivity or common support is required. -/
theorem uniform_types {S : Set (Space m)} (hs : IsCompact S) (hne : S.Nonempty)
    (U : Space m) (hu : Uᴴ * U = 1)
    (h : ∀ X ∈ S, ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (n : ℕ) :
    ∃ f : (Fin m → Fin (n+1)) → ↥S, ∀ X ∈ S,
      matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n := by
  apply uniform_monomials hs hne U hu h n (fun c : Fin m → Fin (n+1) => fun j => (c j).val)
  intro z
  exact ⟨fun j => ⟨_,Nat.lt_succ_of_le ((Multiset.count_le_card j
      (z : Multiset (Fin m))).trans_eq z.2)⟩,fun _ => rfl⟩

end QuantumSpectral

#print axioms QuantumSpectral.uniform_monomials
#print axioms QuantumSpectral.uniform_types
