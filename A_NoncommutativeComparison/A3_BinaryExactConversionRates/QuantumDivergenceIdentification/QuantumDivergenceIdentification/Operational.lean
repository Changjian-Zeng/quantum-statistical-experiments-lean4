import QuantumDivergenceIdentification.Witnesses
import BinaryRatesClean

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open ArcRates PinnedRates
open CatalystCenterPetz (asymptoticRateOf)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))

def Large (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ Φ : CPTPMap (Fin n → I) (Fin n → G),
    ∀ i : Fin 2, Φ.apply (tensorPowerMat (X i) n) = tensorPowerMat (Y i) n

def Catalytic (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A B : Sq J),
    IsQuantumState A ∧ IsQuantumState B ∧ A * B ≠ 0 ∧
      ∃ Φ : CPTPMap ((Fin 1 → I) × J) ((Fin 1 → G) × J), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (X i) 1 ⊗ₖ binaryRows A B i) =
          tensorPowerMat (Y i) 1 ⊗ₖ binaryRows A B i

theorem table_rates :
    NestOrder.span R (pack hx) (pack hy) = tableQuantumValue hx hy ∧
    asymptoticRateOf (overlapBlocks X Y) = tableQuantumValue hx hy ∧
    tableQuantumValue hx hy =
      sInf (NestTensor.ratios (fun f : FullSet => f.val (pack hx)) (fun f => f.val (pack hy))) := by
  obtain ⟨h,k,_⟩ := table_physical hx hy
  exact ⟨(physical hx hy).symm.trans h,k,h.symm.trans (rates hx hy).1⟩

include hx hy in
theorem large_aux : Large X Y → Catalytic X Y := by
  rintro ⟨N,h⟩
  exact cycle_equal hx hy (Nat.succ_pos N) (h (N+1) (Nat.le_succ _))

theorem above (h : 1 < tableQuantumValue hx hy) : Large X Y ∧ Catalytic X Y := by
  have l : Large X Y := by
    obtain ⟨N,g⟩ := table_below hx hy (R := 1) zero_le_one (by simpa using h)
    refine ⟨N,fun n hn => ?_⟩
    have q : plainBlocks X Y n ⌊(1:ℝ)*n⌋₊ := g n hn
    change plainBlocks X Y n n
    simpa using q
  exact ⟨l,large_aux hx hy l⟩

theorem necessary (h : Large X Y ∨ Catalytic X Y) : 1 ≤ tableQuantumValue hx hy := by
  have e : overlapBlocks X Y 1 1 := h.elim (large_aux hx hy) id
  rw [← ENNReal.ofReal_one,← (table_physical hx hy).2.2]
  intro r hr lt
  exact overlap_cancel hx hy e one_pos r hr (by simpa)

include hx hy in
theorem outside (no : ¬ PairTests X Y) : ¬Large X Y ∧ ¬Catalytic X Y := by
  have a : tableQuantumValue hx hy = 0 :=
    (table_physical hx hy).1.symm.trans (pair_failed hx hy no).2.1
  apply not_or.mp
  intro h
  have b := necessary hx hy h
  rw [a] at b
  exact one_pos.not_ge b

theorem comparison (e : pack hy ∈ physicalOrder.domain (pack hx)) :
    ((∀ k : face physicalOrder (pack hx), k.val ⟨pack hy,e⟩ < 1) ↔
      1 < tableQuantumValue hx hy) ∧
    ((∀ k : face physicalOrder (pack hx), k.val ⟨pack hy,e⟩ < 1) →
      Large X Y ∧ Catalytic X Y) ∧
    (Large X Y ∨ Catalytic X Y → ∀ k : face physicalOrder (pack hx), k.val ⟨pack hy,e⟩ ≤ 1) := by
  have a := (strict_iff physicalOrder (pack hx) ⟨_,e⟩).symm
  have b := weak_iff physicalOrder (pack hx) ⟨_,e⟩
  change (_ ↔ 1 < NestOrder.span R (pack hx) (pack hy)) at a
  change (1 ≤ NestOrder.span R (pack hx) (pack hy) ↔ _) at b
  rw [(table_rates hx hy).1] at a b
  exact ⟨a,fun h => above hx hy (a.mp h), fun h => b.mp (necessary hx hy h)⟩

end QuantumDivergenceIdentification
