import QuantumCommon.CatBlocks
import QuantumCommon.PolicyBoundary
import QuantumCat.PureQuantumCatalysis

/-! Equal-length activation. The same qubit works at every length, but only
at length one does the optimum require a noncommuting auxiliary. -/
namespace QuantumCommon
open QuantumCat

theorem bit_activation :
    IsFaithfulExperiment binaryCatX4 ∧ IsFaithfulExperiment binaryCatY4 ∧
    IsIrreducibleExperiment binaryCatX4 ∧ IsIrreducibleExperiment binaryCatY4 ∧
    FaithfulAux binaryCatKubit ∧ binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0 ∧
    plainBlocks binaryCatX4 binaryCatKubit 1 1 ∧
    ∀ n, fixedBlocks binaryCatX4 binaryCatY4 binaryCatKubit n n := by
  obtain ⟨hx, hy, ix, iy, _, _, ⟨hk, hc, g, p⟩, _⟩ := binaryCat_pure_quantum_catalysis_master
  refine ⟨hx, hy, ix, iy, ⟨by decide, (cat_faithful_iff _).mp hk⟩, hc,
    (cat_exact_iff _ _).mp p, fun n => ?_⟩
  have st := fixed_stable binaryCatX4 binaryCatY4 binaryCatKubit (fun i => (hx i).2) (fun i => (hy i).2)
  simpa only [one_mul] using repeat_block st ((cat_single_fixed_iff _ _ _).mp g) n

theorem bit_plain_iff (n : ℕ) : plainBlocks binaryCatX4 binaryCatY4 n n ↔ n ≠ 1 := by
  obtain ⟨hx, hy, _, _, _, hno, _, hp⟩ := binaryCat_pure_quantum_catalysis_master
  constructor
  · rintro g rfl
    exact hno ((cat_exact_iff _ _).mpr g)
  · intro hn
    by_cases h : n = 0
    · subst n
      exact (plain_stable binaryCatX4 binaryCatY4 (fun i => (hx i).2) (fun i => (hy i).2)).empty 0
    exact (cat_plain_iff _ _ n n).mp (hp n (by omega))

theorem bit_one_requires_noncommuting {c : ℕ} (K : Experiment 2 c) (hk : PairwiseAux K)
    (g : fixedBlocks binaryCatX4 binaryCatY4 K 1 1) :
    K 0 * K 1 ≠ K 1 * K 0 ∧ 2 ≤ c := by
  have hu := (cat_pairwise_iff K).mpr hk
  have hg := (cat_single_fixed_iff _ _ K).mpr g
  have hno := binaryCat_pure_quantum_catalysis_master.2.2.2.2.1 c K hu
  refine ⟨fun eq => hno eq hg, ?_⟩
  by_contra! h
  have hc : c = 1 := by have := hk.1; omega
  subst c
  exact no_1d_catalyst_binaryCatX4_binaryCatY4 K hu hg

/-- Any fixed commuting pairwise auxiliary has exactly the plain diagonal. -/
theorem bit_commuting_iff {c : ℕ} (K : Experiment 2 c) (hk : PairwiseAux K)
    (hc : K 0 * K 1 = K 1 * K 0) (n : ℕ) :
    fixedBlocks binaryCatX4 binaryCatY4 K n n ↔ n ≠ 1 := by
  constructor
  · rintro g rfl
    exact (bit_one_requires_noncommuting K hk g).1 hc
  · intro hn
    exact exact_kron ((bit_plain_iff n).mpr hn) (exact_id K)

theorem bit_scalar_witness :
    ∃ K : Experiment 2 1, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n, fixedBlocks binaryCatX4 binaryCatY4 K n n ↔ n ≠ 1 := by
  let K : Experiment 2 1 := fun _ => 1
  have hx : IsFaithfulExperiment K := fun _ => ⟨isPD_one 1, by simp [K, Matrix.trace]⟩
  have hk : FaithfulAux K := ⟨by decide, (cat_faithful_iff K).mp hx⟩
  exact ⟨K, hk, rfl, bit_commuting_iff K (faithful_aux_pairwise hk) rfl⟩

/-- Simultaneous sharp lower bound among pairwise auxiliaries and attainment
by faithful auxiliaries. The scalar and qubit witnesses are fixed above. -/
theorem bit_minimum (n : ℕ) :
    (∃ K : Experiment 2 (if n = 1 then 2 else 1),
      FaithfulAux K ∧ fixedBlocks binaryCatX4 binaryCatY4 K n n) ∧
    ∀ c (K : Experiment 2 c), PairwiseAux K → fixedBlocks binaryCatX4 binaryCatY4 K n n →
      (if n = 1 then 2 else 1) ≤ c := by
  by_cases h : n = 1
  · subst n
    rw [ite_eq_left rfl]
    obtain ⟨_, _, _, _, hk, _, _, g⟩ := bit_activation
    exact ⟨⟨binaryCatKubit, hk, g 1⟩, fun _ K hu hf => (bit_one_requires_noncommuting K hu hf).2⟩
  · rw [ite_eq_right h]
    obtain ⟨K, hk, _, hg⟩ := bit_scalar_witness
    exact ⟨⟨K, hk, (hg n).mpr h⟩, fun _ _ hu _ => hu.1⟩

/-- One register is chosen before any lengths are requested.
Even for the empty request family, admissibility still requires a register. -/
theorem bit_family_bound (T : ℕ → Prop) (d : ℕ) :
    (∃ c ≤ d, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, T n → fixedBlocks binaryCatX4 binaryCatY4 K n n) ↔
      0 < d ∧ (¬ T 1 ∨ 2 ≤ d) := by
  constructor
  · rintro ⟨c, h, L, hu, g⟩
    exact ⟨lt_of_lt_of_le hu.1 h, or_iff_not_imp_left.mpr fun t =>
      (bit_one_requires_noncommuting L hu (g 1 (not_not.mp t))).2.trans h⟩
  · rintro ⟨hd, ht | h⟩
    · obtain ⟨K, hk, _, hg⟩ := bit_scalar_witness
      exact ⟨1, hd, K, faithful_aux_pairwise hk, fun n hn =>
        (hg n).mpr (by rintro rfl; exact ht hn)⟩
    · obtain ⟨_, _, _, _, hk, _, _, g⟩ := bit_activation
      exact ⟨2, h, binaryCatKubit, faithful_aux_pairwise hk, fun n _ => g n⟩

/-- DimensionBound is an upper bound on the chosen auxiliary dimension. -/
theorem bit_bound_iff (n d : ℕ) :
    (∃ c ≤ d, ∃ K : Experiment 2 c, PairwiseAux K ∧ fixedBlocks binaryCatX4 binaryCatY4 K n n) ↔
      0 < d ∧ (n ≠ 1 ∨ 2 ≤ d) := by
  simpa only [forall_eq', ne_eq] using bit_family_bound (fun m => n = m) d

end QuantumCommon
