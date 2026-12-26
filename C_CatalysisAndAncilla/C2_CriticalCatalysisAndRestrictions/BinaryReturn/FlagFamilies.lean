import QuantumCommon.FullDistinction

namespace FlagCriteria
open QuantumCommon QuantumCat

def Feasible (T : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  (∀ n m, T n m → m ≤ n) ∧ 0 < b ∧ (¬ T 1 1 ∨ 2 ≤ b)

/-- Comparison for arbitrary sets of requests using one common register. -/
theorem families : ∃ X Y : Experiment 2 6, Realizes (adjacentLengths 2) X Y ∧
    (∀ n m, (plainBlocks X Y n m ↔ m < n ∨ m = n ∧ n ≠ 1) ∧
      (plainBlocks binaryCatX4 binaryCatY4 n m ↔ m < n ∨ m = n ∧ n ≠ 1)) ∧
    ∀ T b, (requestDimensionBound X Y T b false ↔ Feasible T b) ∧
      (requestDimensionBound X Y T b true ↔ Feasible T b) ∧
      (requestDimensionBound binaryCatX4 binaryCatY4 T b false ↔ Feasible T b) ∧
      (requestDimensionBound binaryCatX4 binaryCatY4 T b true ↔
        (∀ n m, T n m → m ≤ n) ∧ 0 < b ∧ ¬ T 1 1) ∧
      ((requestDimensionBound binaryCatX4 binaryCatY4 T b false ∧
        ¬ requestDimensionBound binaryCatX4 binaryCatY4 T b true) ↔
        (∀ n m, T n m → m ≤ n) ∧ T 1 1 ∧ 2 ≤ b) := by
  obtain ⟨X,Y,hx,_,_,_,_,eq,tab⟩ := full_distinction
  refine ⟨X,Y,hx,fun n m => ⟨(eq n m).trans (bit_plain_full n m),bit_plain_full n m⟩,?_⟩
  intro T b
  obtain ⟨both,same,comm,bit⟩ := tab T b
  have h := both.symm.trans (same.trans comm)
  refine ⟨same.trans comm,comm,h,bit,?_⟩
  rw [h,bit]
  constructor
  · rintro ⟨⟨cap,hb,e⟩,hno⟩
    have u : T 1 1 := by
      by_contra hn
      exact hno ⟨cap,hb,hn⟩
    exact ⟨cap,u,e.resolve_left (not_not.mpr u)⟩
  · rintro ⟨cap,u,hb⟩
    exact ⟨⟨cap,by omega,.inr hb⟩,fun f => f.2.2 u⟩

theorem noncommuting_iff (T : ℕ → ℕ → Prop) (b : ℕ) :
    (∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧ K 0 * K 1 ≠ K 1 * K 0 ∧
      ∀ n m, T n m → fixedBlocks binaryCatX4 binaryCatY4 K n m) ↔
    (∀ n m, T n m → m ≤ n) ∧ 2 ≤ b := by
  constructor
  · rintro ⟨c,le,K,hk,nc,g⟩
    refine ⟨fun n m h => bit_fixed_ceiling hk (g n m h),?_⟩
    by_contra! bad
    have e : c = 1 := by
      have := hk.1
      omega
    subst c
    apply nc
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,mul_comm]
  · rintro ⟨cap,hb⟩
    obtain ⟨_,_,_,_,hk,nc,_,g⟩ := bit_activation
    have aux := faithful_aux_pairwise hk
    exact ⟨2,hb,binaryCatKubit,aux,nc,(bit_requests_iff aux T).mpr ⟨cap,fun n _ => g n⟩⟩

end FlagCriteria
