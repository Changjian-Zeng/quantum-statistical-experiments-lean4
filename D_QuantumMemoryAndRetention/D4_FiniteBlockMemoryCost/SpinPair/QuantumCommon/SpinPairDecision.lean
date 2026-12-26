import QuantumCommon.SpinDecision

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


theorem spin_pair_rows_state {p q c s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hu : c^2+s^2=1) (n : ℕ) (a : Bool) :
    IsQuantumState (blockDiagonal' (spinPairRows p q c s n a)) := by
  cases a
  · change IsQuantumState (blockDiagonal' (spinFirst p n))
    rw [← spin_first_blocks]
    exact spin_record_state n hp (by linarith)
  · change IsQuantumState (blockDiagonal' (spinRow q c s n))
    rw [← spin_second_blocks]
    exact spin_turn_state n hq (by linarith) hu

def spinOriginal (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) (n m k : ℕ) (ε : Bool → ℝ) : Prop :=
  ∃ K : CPTPMap (Fin n → Fin 2) (Fin m → Fin 2),
    (∀ j, (K.kraus j).rank ≤ k) ∧
    (∑ i, |(spin_diff_hermitian K X hx).eigenvalues i|)/2 ≤ ε false ∧
    (∑ i, |(spin_diff_hermitian K Y hy).eigenvalues i|)/2 ≤ ε true

theorem spin_original_iff (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) (n m k : ℕ) (ε : Bool → ℝ) :
    spinOriginal X Y hx hy n m k ε ↔
      spinTask k (spinPairInput X Y n) (spinPairInput X Y m) ε := by
  constructor
  · rintro ⟨K,hk,hx',hy'⟩
    refine ⟨K,hk,?_⟩
    rintro (_|_)
    · exact ⟨spin_trace_match K X hx,spin_diff_hermitian K X hx,hx'⟩
    · exact ⟨spin_trace_match K Y hy,spin_diff_hermitian K Y hy,hy'⟩
  · rintro ⟨K,hk,h⟩
    exact ⟨K,hk,(h false).2.elim fun _ hi => hi,(h true).2.elim fun _ hi => hi⟩

theorem spin_pair_decision (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    :
    ∃ p q c s : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ 0 ≤ q ∧ q ≤ 1/2 ∧ 0 ≤ c ∧ 0 ≤ s ∧
      c^2+s^2=1 ∧ ∀ n m k ε, spinOriginal X Y hx hy n m k ε ↔
        spinLocal k (spinPairRows p q c s n) (spinPairRows p q c s m) ε := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,h⟩ :=
    spin_pair_exact X Y hx hy
  refine ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,fun n m k ε => ?_⟩
  have ht := spin_pair_rows_state hp hp' hq hq' hu
  exact (spin_original_iff X Y hx hy n m k ε).trans
    ((spin_pair_task h ε).trans (spin_local_iff _ _ _ (ht n) (ht m)))

theorem spin_pair_interior_decision (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q c s : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < c ∧ 0 < s ∧
      c^2+s^2=1 ∧ ∀ n m k ε, spinOriginal X Y hx hy n m k ε ↔
        spinLocal k (spinPairRows p q c s n) (spinPairRows p q c s m) ε := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,h⟩ :=
    spin_pair_strict X Y hx hy hX hY hne
  refine ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,fun n m k ε => ?_⟩
  have ht := spin_pair_rows_state hp.le hp'.le hq.le hq'.le hu
  exact (spin_original_iff X Y hx hy n m k ε).trans
    ((spin_pair_task h ε).trans (spin_local_iff _ _ _ (ht n) (ht m)))

end QuantumCommon
