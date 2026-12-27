import AcoFFixed

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter Topology CatalystCenterPetz

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α : Type} {l : Filter α}

omit [Fintype ι] [Nonempty ι] in
theorem f_connect {X A : ι → Sq I} {B : ι → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (ha : ∀ i, IsQuantumState (A i))
    (hb : ∀ i, IsQuantumState (B i)) {n k c : ℕ} (hn : 0 < n)
    (hk : 0 < k) (h : plainBlocks X A (k+c) k) (hg : plainBlocks A B n n) :
    (k:ℝ) / (k+c) ∈ blockSlopes (plainBlocks X B) := by
  have hm := repeat_block (plain_stable X A (fun i => (hx i).2) (fun i => (ha i).2)) h n
  have ht := repeat_block (plain_stable A B (fun i => (ha i).2) (fun i => (hb i).2)) hg k
  rw [Nat.mul_comm n k] at ht
  refine ⟨(k+c)*n,k*n,Nat.mul_pos (Nat.add_pos_left hk _) hn,exact_trans hm ht,?_⟩
  push_cast
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem f_slope [Nonempty I] [Nonempty J]
    {X : ι → Sq I} {Y : ι → Sq J} {A : α → ι → Sq I} {B : α → ι → Sq J}
    (hx : ∀ i, IsFaithfulState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i))
    (ha : ∀ i, Tendsto (fun z => A z i) l (𝓝 (X i)))
    (hb : Tendsto B l (𝓝 Y))
    (hs : ∃ᶠ z in l, (∀ i, IsQuantumState (A z i)) ∧ (∀ i, IsQuantumState (B z i)) ∧
      ∃ n : ℕ, 0 < n ∧ plainBlocks (A z) (B z) n n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ a ∈ upperBounds (blockSlopes (plainBlocks X Y)), r ≤ a := by
  let S : Set α := {z | (∀ i, IsQuantumState (A z i)) ∧ (∀ i, IsQuantumState (B z i)) ∧
      ∃ n : ℕ, 0 < n ∧ plainBlocks (A z) (B z) n n}
  let L := l ⊓ Filter.principal S
  have hL : L.NeBot := Filter.frequently_iff_neBot.mp hs
  have hS : ∀ᶠ z in L, z ∈ S := (Filter.eventually_principal.mpr (fun _ h => h)).filter_mono
    inf_le_right
  obtain ⟨c,hc⟩ := f_fixed (Z := A) (l := L) hx hi
    (hS.mono (fun _ h => h.1)) (fun i => (ha i).mono_left inf_le_left)
  obtain ⟨k,hk⟩ := exists_nat_gt (r*c/(1-r))
  have h1 : 0 < 1-r := by linarith
  have hk' : (0:ℝ) < k := (show 0 ≤ r*c/(1-r) by positivity).trans_lt hk
  have ht : r < (k:ℝ)/(k+c) := by
    rw [lt_div_iff₀ (by positivity : 0 < (k:ℝ)+c)]
    linarith [(div_lt_iff₀ h1).mp hk]
  have hx' := fun i => (hx i).isQuantumState
  apply near_slope_upper hx' hy hr
  apply (hb.mono_left (show L ≤ l from inf_le_left)).frequently
  refine ((hc k).and hS).frequently.mono ?_
  rintro z ⟨hf,hA,hB,n,hn,he⟩
  exact ⟨hB,_,f_connect hx' hA hB hn (Nat.cast_pos.mp hk') hf he,ht⟩

end ArithmeticCriticalObstruction
