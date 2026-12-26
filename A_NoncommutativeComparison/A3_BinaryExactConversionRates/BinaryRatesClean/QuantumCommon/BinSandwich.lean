import QuantumCommon.BinUniform
import QuantumCommon.BinPointPost

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}


variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}

/-- A uniform horizontal bound, including zero output and zero input.
    Both rows of each change of representation use one channel. -/
theorem binSandwich (hx : ∀ i, IsQuantumState (X i))
    (hu : binFailure X < 1)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (fa : (A 0).PosDef) (fb : (B 0).PosDef)
    (p : Exact X A) (u : Exact A X) (s : Exact Y B) (v : Exact B Y) :
    ∃ L : ℕ, (∀ n m, plainBlocks X Y n m → BinFixedTest A B L n m) ∧
      (∀ n m, BinFixedTest A B L n m →
        plainBlocks X Y (n + binFlagCount (5/2) (binFailure X)) m) := by
  obtain ⟨L,hL⟩ := binFixed_bounds fa fb (ha 0).2
  rw [mean_plain_rebase u p v s] at hL
  refine ⟨L,hL,fun n m h => ?_⟩
  exact binDirect_plain hx hu (by norm_num : (2:ℝ) ≤ 5) (K := L*(n+m)+3)
    ⟨(Fin n → H),(Fin m → D),inferInstanceAs (Fintype (Fin n → H)),
    inferInstanceAs (DecidableEq (Fin n → H)),inferInstanceAs (Fintype (Fin m → D)),
    inferInstanceAs (DecidableEq (Fin m → D)),fun i => tensorPowerMat (A i) n,
    fun i => tensorPowerMat (B i) m,tensorPowerMat_isQuantumState (ha 0) n,
    tensorPowerMat_isQuantumState (hb 0) m,exact_power p n,exact_power u n,
    exact_power s m,exact_power v m,h⟩

theorem binSandwich_min {S T : Set ℕ} {j : ℕ} (hs : S ⊆ T) (ht : ∀ n ∈ T, n+j ∈ S) :
    (S = ∅ ∧ T = ∅) ∨ ∃ a b, IsLeast S a ∧ IsLeast T b ∧ b ≤ a ∧ a ≤ b+j := by
  classical
  by_cases h : T.Nonempty
  · obtain ⟨n,hn⟩ := h
    have te : ∃ i, i ∈ T := ⟨n,hn⟩
    have se : ∃ i, i ∈ S := ⟨n+j,ht n hn⟩
    exact Or.inr ⟨Nat.find se,Nat.find te,
      ⟨Nat.find_spec se,fun _ hi => Nat.find_min' se hi⟩,
      ⟨Nat.find_spec te,fun _ hi => Nat.find_min' te hi⟩,
      Nat.find_min' te (hs (Nat.find_spec se)),Nat.find_min' se (ht _ (Nat.find_spec te))⟩
  · exact Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp (fun he => h (he.mono hs)),
      Set.not_nonempty_iff_eq_empty.mp h⟩

theorem binSandwich_cost (hx : ∀ i, IsQuantumState (X i))
    (hu : binFailure X < 1)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (fa : (A 0).PosDef) (fb : (B 0).PosDef)
    (p : Exact X A) (u : Exact A X) (s : Exact Y B) (v : Exact B Y) :
    ∃ L : ℕ, ∀ m : ℕ,
      let S := {n | plainBlocks X Y n m}
      let T := {n | BinFixedTest A B L n m}
      (S = ∅ ∧ T = ∅) ∨ ∃ a b, IsLeast S a ∧ IsLeast T b ∧ b ≤ a ∧
        a ≤ b + binFlagCount (5/2) (binFailure X) := by
  obtain ⟨L,hL,hR⟩ := binSandwich hx hu ha hb fa fb p u s v
  exact ⟨L,fun m => binSandwich_min (fun n hn => hL n m hn) (fun n hn => hR n m hn)⟩
end QuantumCommon
