import QuantumCommon.BitActivation
import QuantumCommon.FullFiber

/-! Equal nontrivial binary root fidelities bound the output length.
Applied to the bit example this leaves only the request (1,1) sensitive
to the choice of an admissible auxiliary. -/
namespace QuantumCommon
open Matrix QuantumCat

private theorem tensor_conj {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    {X : Experiment 2 d} (h : X 0 = M * X 1 * M) (n : ℕ) :
    matTensorPow M n * expTensorPow X n 1 * matTensorPow M n = expTensorPow X n 0 := by
  simp only [expTensorPow, matTensorPow_mul, ← h]

private theorem tensor_one {d : ℕ} :
    ∀ k, matTensorPow (1 : Matrix (Fin d) (Fin d) ℂ) k = 1
  | 0 => rfl
  | k+1 => by
      rw [matTensorPow, tensor_one k, matTensor_one]
      rfl

private theorem tensor_hermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hh : M.IsHermitian) : ∀ k, (matTensorPow M k).IsHermitian
  | 0 => isHermitian_one
  | k+1 => isHermitian_matTensor (tensor_hermitian hh k) hh

/-- A shared root fidelity strictly between zero and one rules out every
strict increase of copy number. The two congruence operators may differ. -/
theorem common_root_fidelity_ceiling {a b : ℕ} {X : Experiment 2 a} {Y : Experiment 2 b}
    {M : Matrix (Fin a) (Fin a) ℂ} {L N : Matrix (Fin b) (Fin b) ℂ}
    {f : ℝ} (hx : IsFaithfulExperiment X) (hm : M.IsHermitian)
    (hl : L.IsHermitian) (hn : IsPD N) (hln : L * N = 1) (hnl : N * L = 1)
    (x : X 0 = M * X 1 * M) (y : Y 0 = L * Y 1 * L)
    (u : trace (X 1 * M) = (f : ℂ)) (v : trace (Y 1 * L) = (f : ℂ))
    (hp : 0 < f) (hlt : f < 1) {n m : ℕ} (g : plainBlocks X Y n m) : m ≤ n := by
  obtain ⟨Φ, hΦ⟩ := (cat_plain_iff X Y n m).mpr g
  have hpd : ∀ k, IsPD (matTensorPow N k) := by
    intro k
    induction k with
    | zero => exact isPD_one 1
    | succ _ ih => exact ih.matTensor hn
  have fg := root_fidelity_monotone_cptp Φ ((hx.tensorPow n 1).1.isPSD)
    (tensor_hermitian hm n) (tensor_hermitian hl m) (hpd m).isPSD
    (by rw [matTensorPow_mul, hln, tensor_one])
    (by rw [matTensorPow_mul, hnl, tensor_one])
    (tensor_conj x n) (tensor_conj y m) (hΦ 0) (hΦ 1)
  dsimp only [expTensorPow] at fg
  rw [matTensorPow_mul, matTensorPow_mul, matTensorPow_trace, matTensorPow_trace,
    u, v, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at fg
  exact le_of_not_gt fun h => (pow_lt_pow_right_of_lt_one₀ hp hlt h).not_ge fg

theorem bit_fidelity :
    let f : ℝ := (10 / 27) * Real.sqrt (729 / 205)
    trace (binaryCatX4 1 * binaryCatM4) = (f : ℂ) ∧ 0 < f ∧ f < 1 := by
  refine ⟨?_, by positivity, ?_⟩
  · norm_num [binaryCatX4, binaryCatM4, Matrix.trace, Matrix.diag, mul_diagonal,
      binaryCatBXReal, binaryCatM4Vec, Fin.sum_univ_succ]
    ring
  · have h := Real.sq_sqrt (show (0:ℝ) ≤ 729 / 205 by norm_num)
    nlinarith [sq_nonneg (Real.sqrt ((729:ℝ)/205) - 1)]

theorem bit_plain_ceiling {n m : ℕ} (g : plainBlocks binaryCatX4 binaryCatY4 n m) : m ≤ n := by
  obtain ⟨u, hp, hlt⟩ := bit_fidelity
  exact common_root_fidelity_ceiling isFaithful_binaryCatX4 (isHermitian_diagonal_real binaryCatM4Vec)
    (isHermitian_diagonal_real binaryCatM4Vec)
    (isPD_diagonal_real (fun i => inv_pos.mpr (binaryCatM4Vec_pos i)))
    binaryCatM4_mul_inv.1 binaryCatM4_mul_inv.2 binaryCatX4_row0_eq_M4_conj binaryCatY4_row0_eq_M4_conj
    u (binaryCat_root_fidelity_eq.trans u) hp hlt g

theorem bit_plain_full (n m : ℕ) :
    plainBlocks binaryCatX4 binaryCatY4 n m ↔ m < n ∨ (m = n ∧ n ≠ 1) := by
  constructor
  · intro g
    rcases lt_or_eq_of_le (bit_plain_ceiling g) with hlt | rfl
    · exact .inl hlt
    · exact .inr ⟨rfl, (bit_plain_iff _).mp g⟩
  · have st := plain_stable binaryCatX4 binaryCatY4 (fun i => (isFaithful_binaryCatX4 i).2)
      (fun i => (isFaithful_binaryCatY4 i).2)
    rintro (hlt | ⟨rfl, hn⟩)
    · by_cases e : n = 1
      · have : m = 0 := by omega
        subst m
        exact st.empty _
      exact st.down ((bit_plain_iff _).mpr e) hlt.le
    · exact (bit_plain_iff _).mpr hn

theorem bit_fixed_ceiling {c : ℕ} {K : Experiment 2 c} (hk : PairwiseAux K)
    {n m : ℕ} (g : fixedBlocks binaryCatX4 binaryCatY4 K n m) : m ≤ n :=
  binary_overlap_ceiling (by decide : 2 ≤ 4) isFaithful_binaryCatX4 isFaithful_binaryCatY4.isValid
    isIrreducible_binaryCatX4 (fun _ _ _ => bit_plain_ceiling) hk g

theorem bit_requests_iff {c : ℕ} {K : Experiment 2 c} (hk : PairwiseAux K)
    (T : ℕ → ℕ → Prop) :
    (∀ n m, T n m → fixedBlocks binaryCatX4 binaryCatY4 K n m) ↔
      (∀ n m, T n m → m ≤ n) ∧ (∀ n, T n n → fixedBlocks binaryCatX4 binaryCatY4 K n n) := by
  refine ⟨fun f => ⟨fun n m g => bit_fixed_ceiling hk (f n m g), fun n => f n n⟩, ?_⟩
  rintro ⟨cap, diag⟩ n m g
  rcases lt_or_eq_of_le (cap n m g) with hlt | rfl
  · exact exact_kron ((bit_plain_full n m).mpr (.inl hlt)) (exact_id K)
  · exact diag _ g

end QuantumCommon
