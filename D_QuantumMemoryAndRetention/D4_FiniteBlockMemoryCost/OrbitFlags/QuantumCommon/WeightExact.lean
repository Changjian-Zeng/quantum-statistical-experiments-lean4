import QuantumCommon.WeightMixed
import QuantumCommon.WeightExample

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {n m k : ℕ} {p q : Fin 2 → ℝ} {X Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

def optionalDelivery {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (A : Fin 2 → Matrix ι ι ℂ) : Prop :=
  ∃ d, ∃ D : QuantumCat.Experiment 2 d, QuantumCat.IsPairwiseNonOrthogonal D ∧
    ViaMemory k (fun i => A i ⊗ₖ D i) (fun i => A i ⊗ₖ D i)

theorem optional_ordinary {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Fin 2 → Matrix ι ι ℂ} (h : RankExact k A A) : optionalDelivery k A :=
  ⟨1,trivialOrb,trivialOrb_nonorthogonal,(memory_rank_iff _ _ _).mpr (rankExact_trivialOrb h)⟩

theorem grid_memory_exact (hx : binaryFrame X p) (hy : binaryFrame Y q)
    (hX : ∀ i, (X i).PosDef) (hY : ∀ i, (Y i).PosDef)
    (tx : ∀ i, (X i).trace = 1) (ty : ∀ i, (Y i).trace = 1)
    (hi : Function.Injective (ratioGrid (p 0/p 1) (q 0/q 1) n m)) :
    optionalDelivery k (pairedPowers X Y n m) ↔ (n+1)*(m+1) ≤ k := by
  constructor
  · rintro ⟨d,D,hd,h⟩
    let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
    have hl := grid_optional_lower hx hy hX hY tx ty D hd ((memory_rank_iff _ _ _).mp h)
    simpa only [Finset.card_image_of_injective _ hi,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin] using hl
  · exact fun hk => optional_ordinary (rankExact_qubit_pair_upper X Y
      (fun i => (hX i).isHermitian) (fun i => (hY i).isHermitian) hk)

theorem paired_exact (n m k : ℕ) :
    optionalDelivery k (pairedPowers twoPair threePair n m) ↔ (n+1)*(m+1) ≤ k := by
  obtain ⟨hx,tx,p,e,h1,hl,hr,h01,hc⟩ := twoPair_spec
  obtain ⟨hy,ty,q,e',h1',hl',hr',h01',hc'⟩ := threePair_spec
  apply grid_memory_exact (p := p) (q := q) ⟨e,h1,hl,h01,hc⟩
    ⟨e',h1',hl',h01',hc'⟩ hx hy tx ty
  rw [hr,hr']
  exact two_three_injective n m

/-- A fixed pair in dimension four, with free finite classical outcomes. -/
def fourPair (i : Fin 2) := twoPair i ⊗ₖ threePair i

theorem fourPair_density (i : Fin 2) : (fourPair i).PosDef ∧ (fourPair i).trace = 1 := by
  refine ⟨(twoPair_spec.1 i).kronecker (threePair_spec.1 i),?_⟩
  rw [fourPair,trace_kronecker,twoPair_spec.2.1,threePair_spec.2.1,one_mul]

theorem four_memory_exact (n k : ℕ) :
    optionalDelivery k (fun i => tensorPowerMat (fourPair i) n) ↔ (n+1)^2 ≤ k := by
  rw [pow_two,← paired_exact]
  unfold optionalDelivery
  apply exists_congr
  intro d
  apply exists_congr
  intro D
  apply and_congr_right
  intro hd
  let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
  rw [memory_rank_iff,memory_rank_iff]
  exact rankExact_tensor_split_aux twoPair threePair D

theorem four_memory_plain (n k : ℕ) :
    ViaMemory k (fun i => tensorPowerMat (fourPair i) n)
      (fun i => tensorPowerMat (fourPair i) n) ↔ (n+1)^2 ≤ k := by
  rw [memory_rank_iff]
  constructor
  · exact fun h => (four_memory_exact n k).mp (optional_ordinary h)
  · intro hk
    rw [pow_two] at hk
    exact (rankExact_tensor_split twoPair threePair).mpr
      (rankExact_qubit_pair_upper _ _ (fun i => (twoPair_spec.1 i).isHermitian)
        (fun i => (threePair_spec.1 i).isHermitian) hk)

end QuantumCommon
