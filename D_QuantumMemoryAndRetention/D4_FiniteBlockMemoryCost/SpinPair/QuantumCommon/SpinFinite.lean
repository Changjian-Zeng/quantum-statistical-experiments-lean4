import QuantumCommon.SpinCap
import QuantumCommon.SpinSpaceCard
import QuantumCommon.SpinConflict

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n m k : ℕ} {I : Type}

theorem spin_finite (A B : I → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) (ε : I → ℝ) :
    (∃ K : CPTPMap (Fin n → Fin 2) (Fin m → Fin 2),
      (∀ j, (K.kraus j).rank ≤ k) ∧ ∀ i,
      (∑ l, |((K.apply_posSemidef (tensorPowerMat_isQuantumState (ha i) n).1).isHermitian.sub
        (tensorPowerMat_isQuantumState (hb i) m).1.isHermitian).eigenvalues l|)/2 ≤ ε i) ↔
    spinBounded k (fun i => spinImages (A i) n) (fun i => spinImages (B i) m) ε :=
  (spin_task_raw A B ha hb ε).trans spin_cap

theorem spin_pair_finite (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    :
    ∃ p q c s : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ 0 ≤ q ∧ q ≤ 1/2 ∧ 0 ≤ c ∧ 0 ≤ s ∧
      c^2+s^2=1 ∧ ∀ n m k ε, spinOriginal X Y hx hy n m k ε ↔
        spinBounded k (spinPairRows p q c s n) (spinPairRows p q c s m) ε := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,h⟩ := spin_pair_decision X Y hx hy
  exact ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,fun n m k ε => (h n m k ε).trans spin_cap⟩

theorem spin_pair_interior_finite (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q c s : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < c ∧ 0 < s ∧
      c^2+s^2=1 ∧ ∀ n m k ε, spinOriginal X Y hx hy n m k ε ↔
        spinBounded k (spinPairRows p q c s n) (spinPairRows p q c s m) ε := by
  obtain ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,h⟩ := spin_pair_interior_decision X Y hx hy hX hY hne
  exact ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,fun n m k ε => (h n m k ε).trans spin_cap⟩

end QuantumCommon
