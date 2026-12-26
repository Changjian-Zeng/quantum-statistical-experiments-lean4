import QuantumCommon.FcAdjacent

noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory
set_option maxHeartbeats 1800000
variable {F : ℕ → ℕ → Prop} {p q a : ℕ}

theorem fcWindow_floor (p : ℕ) (hq : 0 < q) (n k : ℕ) :
    ⌊(p:ℝ)/q * (↑(n+q*k) : ℝ)⌋₊ = ⌊(p:ℝ)/q * n⌋₊ + p*k := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,div_mul_cancel₀ _ hp.ne',
    ← Nat.cast_mul,Nat.floor_add_natCast (by positivity)]

def FcWindow (F : ℕ → ℕ → Prop) (p q a : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ q → F (q*a+r) ⌊(p:ℝ)/q * (↑(q*a+r) : ℝ)⌋₊

theorem fcWindow_multiple (p : ℕ) (hq : 0 < q) (k : ℕ) :
    ⌊(p:ℝ)/q * (↑(q*k) : ℝ)⌋₊ = p*k := by
  simpa using fcWindow_floor p hq 0 k

theorem fcWindow_tail (hs : BlockStable F) (hq : 0 < q)
    (hw : FcWindow F p q a) (n : ℕ) (hn : q*a+q*(a*(a-1)) ≤ n) :
    F n ⌊(p:ℝ)/q * n⌋₊ := by
  have h : F (q*a) (p*a) := by
    simpa only [Nat.add_zero,fcWindow_multiple p hq] using hw 0 (Nat.zero_le q)
  have g : F (q*(a+1)) (p*(a+1)) := by
    have hg := hw q le_rfl
    rw [← Nat.mul_succ,fcWindow_multiple p hq] at hg
    exact hg
  let t := n-q*a
  let k := t/q
  let r := t%q
  have hk : a*(a-1) ≤ k :=
    (Nat.le_div_iff_mul_le hq).mpr (by unfold t; rw [Nat.mul_comm]; omega)
  have he : q*a+r+q*k = n := by
    rw [Nat.add_assoc,show r+q*k=t from Nat.mod_add_div t q]
    unfold t
    omega
  have hd : F (q*k) (p*k) := by
    apply fcLength_conductor (P := fun l => F (q*l) (p*l)) _ _ h g hk
    · simpa using hs.empty 0
    · intro i j hi hj
      rw [Nat.mul_add,Nat.mul_add]
      exact hs.add hi hj
  rw [← he,fcWindow_floor p hq]
  exact hs.add (hw r (Nat.mod_lt t hq).le) hd

theorem fcWindow_iff (hs : BlockStable F) (p : ℕ) (hq : 0 < q) :
    EventuallyFloor F ((p:ℝ)/q) ↔ ∃ a : ℕ, 0 < a ∧ FcWindow F p q a := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N+1,Nat.succ_pos _,fun r _ => h _ ?_⟩
    have := Nat.le_mul_of_pos_left (N+1) hq
    omega
  · rintro ⟨a,_,h⟩
    exact ⟨_,fcWindow_tail hs hq h⟩

theorem fcPhysical_window {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : ℕ) (hq : 0 < q) :
    EventuallyFloor (plainBlocks X Y) ((p:ℝ)/q) ↔
      ∃ a : ℕ, 0 < a ∧ FcWindow (plainBlocks X Y) p q a :=
  fcWindow_iff (plain_stable _ _ (fun i => (hx i).2) (fun i => (hy i).2)) p hq

end QuantumCommon
