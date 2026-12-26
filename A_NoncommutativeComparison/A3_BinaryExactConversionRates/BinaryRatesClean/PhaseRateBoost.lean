import PhaseRateValue

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert

variable {I G H : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {W : Fin 2 → Sq H}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hw : ∀ i, IsQuantumState (W i))
    (xy : ∀ r : ℝ, 0 ≤ r → r < 1 → EventuallyFloor (plainBlocks X Y) r)
    {a b : ℕ} (ha : 0 < a) (ab : a < b) (yw : plainBlocks Y W a b)

include hx hy hw xy ha ab yw

theorem boost_ratio {r : ℝ} (hr : 0 ≤ r) (lt : r < (b:ℝ)/a) :
    ∃ n m : ℕ, 0 < n ∧ plainBlocks X W n m ∧ r < (m:ℝ)/n := by
  have pa : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have pb : (0:ℝ) < b := Nat.cast_pos.mpr (ha.trans ab)
  obtain ⟨s,lo,hi⟩ := exists_between ((div_lt_one pb).mpr ((lt_div_iff₀ pa).mp lt))
  have ps : 0 ≤ s := (div_nonneg (mul_nonneg hr pa.le) pb.le).trans lo.le
  have hxy := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hyw := plain_stable Y W (fun i => (hy i).2) (fun i => (hw i).2)
  by_contra bad
  apply lo.not_ge
  refine eventual_le_block_bound ?_ (xy s ps hi)
  rintro _ ⟨n,m,hn,p,rfl⟩
  have k := repeat_block hxy p a
  rw [Nat.mul_comm m a] at k
  have t : plainBlocks X W (n*a) (b*m) := exact_trans k (repeat_block hyw yw m)
  have na := Nat.mul_pos hn ha
  have low : (↑(b*m : ℕ):ℝ) / (n*a : ℕ) ≤ r :=
    le_of_not_gt fun v => bad ⟨_,_,na,t,v⟩
  have q := (div_le_iff₀ (Nat.cast_pos.mpr na)).mp low
  push_cast at q
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) pb).mpr
  linarith only [q]

theorem boost_inner {r : ℝ} (hr : 0 ≤ r) (lt : r < (b:ℝ)/a) :
    EventuallyFloor (plainBlocks X W) r := by
  obtain ⟨n,m,hn,t,e⟩ := boost_ratio hx hy hw xy ha ab yw hr lt
  exact eventual_of_better_block
    (plain_stable X W (fun i => (hx i).2) (fun i => (hw i).2)) hn t hr e

theorem boost_block : ∃ n m : ℕ, 0 < n ∧ n < m ∧ plainBlocks X W n m := by
  have l : (1:ℝ) < (b:ℝ)/a :=
    (one_lt_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_lt.mpr ab)
  obtain ⟨n,m,hn,t,e⟩ := boost_ratio hx hy hw xy ha ab yw zero_le_one l
  exact ⟨n,m,hn,Nat.cast_lt.mp ((one_lt_div (Nat.cast_pos.mpr hn)).mp e),t⟩

theorem boost_above : ∃ r : ℝ, 1 < r ∧ EventuallyFloor (plainBlocks X W) r := by
  have l : (1:ℝ) < (b:ℝ)/a :=
    (one_lt_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_lt.mpr ab)
  obtain ⟨r,hr,lt⟩ := exists_between l
  exact ⟨r,hr,boost_inner hx hy hw xy ha ab yw (zero_le_one.trans hr.le) lt⟩

theorem boost_equal : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → plainBlocks X W n n := by
  have l : (1:ℝ) < (b:ℝ)/a :=
    (one_lt_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_lt.mpr ab)
  obtain ⟨N,h⟩ := boost_inner hx hy hw xy ha ab yw zero_le_one l
  exact ⟨N,fun n hn => by simpa using h n hn⟩

end ArcRates
#print axioms ArcRates.boost_ratio
#print axioms ArcRates.boost_inner
#print axioms ArcRates.boost_block
#print axioms ArcRates.boost_above
#print axioms ArcRates.boost_equal