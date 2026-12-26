import DirectionalReturn.Classical
import DirectionalReturn.First

noncomputable section
namespace DirectionalReturn
open Real Matrix SpectralReturn QuantumCommon FlagCriteria.Radius LatticeReturn BlockDiagMemory
open SymmetricReturn Filter Topology
open scoped Kronecker
variable {C D : Step} {J : ℝ}

theorem short (h : Contact C D J) (hj : 0 < J) {n m : ℕ} (hm : m < n) :
    ∃ (r : ℕ) (w : Fin 2 → Fin r → ℝ), positiveRows w ∧
      fixedBlocks C.diagonal D.diagonal (classicalRegister w) n m := by
  obtain ⟨d,g⟩ := CommonReturn.ordinary_loss h hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp g
  let t := N+d+1
  have ht : 0 < t := by unfold t; omega
  have hn : N ≤ t*n := (show N ≤ t by unfold t; omega).trans
    (Nat.le_mul_of_pos_right t (by omega))
  have le : t*m ≤ t*n-d := by
    have z := Nat.mul_le_mul_left t (show m+1 ≤ n from hm)
    rw [Nat.mul_add,Nat.mul_one] at z
    have : d ≤ t := by unfold t; omega
    omega
  exact classical_rows ht ((plain_stable C.diagonal D.diagonal (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)).down (hN _ hn) le)

def ready (C D : Step) (b : ℕ) (A : ℝ) (n : ℕ) :=
  ∃ (r : ℕ) (w : Fin 2 → Fin r → ℝ), r ≤ b ∧ positiveRows w ∧
    information (classicalRegister w) ≤ A*√(n:ℝ) ∧
    fixedBlocks C.diagonal D.diagonal (classicalRegister w) n (n-1)

theorem ready.mono {n b c : ℕ} {A B : ℝ} (g : ready C D b A n) (le : b ≤ c) (bd : A ≤ B) :
    ready C D c B n := by
  obtain ⟨r,w,hr,hw,lim,ok⟩ := g
  exact ⟨r,w,hr.trans le,hw,lim.trans (mul_le_mul_of_nonneg_right bd (sqrt_nonneg _)),ok⟩

theorem uniform_rows (h : Contact C D J) (hj : 0 < J) :
    ∃ (b : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → ready C D b A n := by
  obtain ⟨_,R,_,_,_,_,_,up,_⟩ := finite_return h hj 1 Nat.zero_lt_one
  obtain ⟨b,event⟩ := up (max 1 (R/2+1))
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  let A := max 1 (R/2+1)
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp event
  have hi : ∀ n : ℕ, N ≤ n → ready C D b A n := by
    intro n hn
    obtain ⟨r,hr,w,hw,ok,lt⟩ := hN n hn
    exact ⟨r,w,hr,hw,(classical_information hw).trans_le lt.le,ok⟩
  have g : ∀ t : ℕ, ∃ (l : ℕ) (B : ℝ), 0 < B ∧ ∀ n : ℕ, 0 < n → N ≤ n+t → ready C D l B n := by
    intro t
    induction t with
    | zero => exact ⟨b,A,hA,fun n _ hn => hi n hn⟩
    | succ t ih =>
      obtain ⟨l,B,hB,s⟩ := ih
      by_cases z : N ≤ t+1
      · exact ⟨l,B,hB,fun n hn _ => s n hn (by omega)⟩
      let m := N-(t+1)
      have hm : 1 ≤ m := by unfold m; omega
      obtain ⟨r,w,hw,ok⟩ := short h hj (show m-1 < m by omega)
      let u := information (classicalRegister w)
      refine ⟨max l r,max B u,hB.trans_le (le_max_left _ _),fun n hn he => ?_⟩
      by_cases eq : n = m
      · subst n
        have le : 1 ≤ √(m:ℝ) := by
          simpa using sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast hm)
        exact ⟨r,w,le_max_right _ _,hw,(le_max_right _ _).trans
          (le_mul_of_one_le_right (hB.le.trans (le_max_left B u)) le),ok⟩
      exact (s n hn (by unfold m at eq; omega)).mono (le_max_left _ _) (le_max_left _ _)
  obtain ⟨l,B,hB,s⟩ := g N
  exact ⟨l,B,hB,fun n hn => s n hn (by omega)⟩

end DirectionalReturn
