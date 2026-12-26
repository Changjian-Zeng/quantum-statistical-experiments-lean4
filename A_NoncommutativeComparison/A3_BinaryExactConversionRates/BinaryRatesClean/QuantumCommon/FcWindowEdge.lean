import QuantumCommon.FcWindow

noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory
set_option maxHeartbeats 1800000

def fcEvenEdge (q n m : ℕ) : Prop := q*m ≤ n ∧ (q*m = n → m%2 = 0)

theorem fcEven_stable {q : ℕ} (hq : 0 < q) : BlockStable (fcEvenEdge q) := by
  constructor
  · intro n
    simp [fcEvenEdge]
  · intro i m j l h g
    unfold fcEvenEdge at *
    rw [Nat.mul_add]
    omega
  · intro i m l h hl
    rcases hl.eq_or_lt with e|e
    · rwa [e]
    · have hlt := (Nat.mul_lt_mul_of_pos_left e hq).trans_le h.1
      exact ⟨hlt.le,fun he => False.elim (hlt.ne he)⟩

theorem fcEven_short {q : ℕ} (hq : 0 < q) (b : ℕ) :
    (∀ r : ℕ, r < q → fcEvenEdge q (q*(2*b)+r)
      ⌊((1:ℝ)/q) * (↑(q*(2*b)+r) : ℝ)⌋₊) ∧
    ¬ EventuallyFloor (fcEvenEdge q) ((1:ℝ)/q) := by
  constructor
  · intro r hr
    have h : ⌊((1:ℝ)/q)*r⌋₊ = 0 := by
      apply Nat.floor_eq_zero.mpr
      rw [one_div,inv_mul_eq_div]
      exact (div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hr)
    have hf := fcWindow_floor 1 hq r (2*b)
    rw [Nat.cast_one,h,Nat.zero_add,Nat.one_mul,add_comm r] at hf
    rw [hf]
    unfold fcEvenEdge
    omega
  · rintro ⟨N,h⟩
    have hg := h (q*(2*N+1)) (le_trans (by omega : N ≤ 2*N+1)
      (Nat.le_mul_of_pos_left _ hq))
    have hf := fcWindow_multiple 1 hq (2*N+1)
    rw [Nat.cast_one,Nat.one_mul] at hf
    rw [hf] at hg
    have := hg.2 rfl
    omega

theorem fcFlag_window {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (J : Finset (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (p : ℕ) {q : ℕ} (hq : 0 < q) :
    EventuallyFloor (plainBlocks (fcRows X (fcMass J s)) Y) ((p:ℝ)/q) ↔
    ∃ a : ℕ, 0 < a ∧ ∀ r : ℕ, r ≤ q →
      FcAt (fcBlock X (q*a+r)) (fcBlock Y ⌊(p:ℝ)/q * (↑(q*a+r) : ℝ)⌋₊)
        J ((↑(q*a+r) : ℝ)*s) := by
  have hx' := fcRows_state hx (fun i => (fcMass_pos J _ i).le) (fcMass_le J hs)
  rw [fcPhysical_window hx' hy p hq]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  exact fcRows_power_iff hx (fcBlock_state hy _) hs _

end QuantumCommon
