import QuantumCommon.BitCeiling
import QuantumCommon.Distinction

/-! Even the entire family of bound tests, allowing one shared register
across an arbitrary set of block pairs, does not decide commutativity. -/
namespace QuantumCommon
open QuantumCat
variable {d : ℕ} {X Y : Experiment 2 d}

def requestDimensionBound (X Y : Experiment 2 d) (T : ℕ → ℕ → Prop) (b : ℕ)
    (comm : Bool) : Prop :=
  ∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
    (comm = true → K 0 * K 1 = K 1 * K 0) ∧
    ∀ n m, T n m → fixedBlocks X Y K n m

theorem request_diagonal (T : ℕ → ℕ → Prop) (b : ℕ)
    (red : ∀ {c} {K : Experiment 2 c}, PairwiseAux K →
      ((∀ n m, T n m → fixedBlocks X Y K n m) ↔
        (∀ n m, T n m → m ≤ n) ∧ (∀ n, T n n → fixedBlocks X Y K n n))) :
    (requestDimensionBound X Y T b false ↔
      (∀ n m, T n m → m ≤ n) ∧ diagonalDimensionBound X Y (fun n => T n n) b) ∧
    (requestDimensionBound X Y T b true ↔
      (∀ n m, T n m → m ≤ n) ∧ commutingDimensionBound X Y (fun n => T n n) b) := by
  constructor
  · constructor
    · rintro ⟨c,hb,K,hk,_,f⟩
      exact ⟨((red hk).mp f).1,c,hb,K,hk,((red hk).mp f).2⟩
    · rintro ⟨hc,c,hb,K,hk,f⟩
      exact ⟨c,hb,K,hk,by simp,(red hk).mpr ⟨hc,f⟩⟩
  · constructor
    · rintro ⟨c,hb,K,hk,hd,f⟩
      exact ⟨((red hk).mp f).1,c,hb,K,hk,hd rfl,((red hk).mp f).2⟩
    · rintro ⟨hc,c,hb,K,hk,hd,f⟩
      exact ⟨c,hb,K,hk,fun _ => hd,(red hk).mpr ⟨hc,f⟩⟩

theorem full_distinction :
    ∃ X Y : Experiment 2 6, Realizes (adjacentLengths 2) X Y ∧
      IsFaithfulExperiment binaryCatX4 ∧ IsFaithfulExperiment binaryCatY4 ∧
      IsIrreducibleExperiment binaryCatX4 ∧ IsIrreducibleExperiment binaryCatY4 ∧
      (∀ n m, plainBlocks X Y n m ↔ plainBlocks binaryCatX4 binaryCatY4 n m) ∧
      ∀ T b,
        (requestDimensionBound X Y T b false ↔ requestDimensionBound binaryCatX4 binaryCatY4 T b false) ∧
        (requestDimensionBound X Y T b false ↔ requestDimensionBound X Y T b true) ∧
        (requestDimensionBound X Y T b true ↔
          (∀ n m, T n m → m ≤ n) ∧ 0 < b ∧ (¬ T 1 1 ∨ 2 ≤ b)) ∧
        (requestDimensionBound binaryCatX4 binaryCatY4 T b true ↔
          (∀ n m, T n m → m ≤ n) ∧ 0 < b ∧ ¬ T 1 1) := by
  obtain ⟨X,Y,r,hx,hy,ix,iy,_,diag,comm,bit⟩ := diagonal_distinction
  refine ⟨X,Y,r,hx,hy,ix,iy,?_,?_⟩
  · intro n m
    rw [r.plain_all,bit_plain_full,adjacent_two_iff]
  intro T b
  obtain ⟨a1,a2⟩ := request_diagonal (X := X) (Y := Y) T b (fun hk => r.requests_iff hk T)
  obtain ⟨b1,b2⟩ := request_diagonal (X := binaryCatX4) (Y := binaryCatY4) T b
    (fun hk => bit_requests_iff hk T)
  refine ⟨?_,?_,?_,?_⟩
  · rw [a1,b1,diag]
  · rw [a1,a2,(r.one_gap_bound _ _).1,comm]
  · rw [a2,comm]
  · rw [b2,bit]

end QuantumCommon
