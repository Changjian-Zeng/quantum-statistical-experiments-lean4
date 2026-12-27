import BlockOrbit
import ChoiSeparation

/-! A single matrix entry per realizable array of pair counts suffices for
each of the linear equations of an invariant Choi matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory StateMixtures
open scoped MatrixOrder ComplexOrder

section Samples
variable {U I : Type} [Fintype U] [DecidableEq I]

/-- The index set omits arrays which are not counts of any pair of words. -/
abbrev PairSample (U I : Type) [Fintype U] [DecidableEq I] :=
  ↥(Set.range (fun p : (U → I) × (U → I) => pairCounts p.1 p.2))

def pairRepresentative (q : PairSample U I) : (U → I) × (U → I) :=
  Classical.choose q.property

theorem pairRepresentative_counts (q : PairSample U I) :
    pairCounts (pairRepresentative q).1 (pairRepresentative q).2 = q.val :=
  Classical.choose_spec q.property

theorem pair_sample_card [DecidableEq U] [Fintype I] :
    Fintype.card (PairSample U I) ≤ (Fintype.card U + 1) ^ (Fintype.card I ^ 2) := by
  have h := Fintype.card_le_of_injective (fun q : PairSample U I => q.val) Subtype.val_injective
  simpa [pow_two] using h

/-- Empty words give one pair even if the alphabet is empty. -/
theorem pair_sample_zero [Fintype I] : Fintype.card (PairSample (Fin 0) I) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  let x : Fin 0 → I := Fin.elim0
  refine ⟨⟨pairCounts x x,⟨(x,x),rfl⟩⟩,?_⟩
  rintro ⟨_,⟨⟨a,b⟩,rfl⟩⟩
  rw [Subsingleton.elim a x,Subsingleton.elim b x]

def onPairSamples (A B : Sq (U → I)) : Prop :=
  ∀ q : PairSample U I,
    A (pairRepresentative q).1 (pairRepresentative q).2 =
    B (pairRepresentative q).1 (pairRepresentative q).2

theorem eq_iff_pair_samples {A B : Sq (U → I)}
    (ha : Invariant (wordsAction U I) A) (hb : Invariant (wordsAction U I) B) :
    A = B ↔ onPairSamples A B := by
  constructor
  · rintro rfl q
    rfl
  intro h
  ext x y : 1
  let q : PairSample U I := ⟨pairCounts x y,⟨(x,y),rfl⟩⟩
  let w := pairRepresentative q
  obtain ⟨e,ex,ey⟩ := pairCounts_perm w.1 w.2 x y (pairRepresentative_counts q)
  have he (M : Sq (U → I)) (hm : Invariant (wordsAction U I) M) :
      M x y = M w.1 w.2 := by
    rw [← ex,← ey]
    exact congrArg (fun D : Sq (U → I) => D w.1 w.2) (hm e)
  exact (he A ha).trans ((h q).trans (he B hb).symm)
end Samples

section Equations
variable {ι I J U V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {C : Sq ((U → I) × (V → J))}

omit [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [DecidableEq J] in
theorem choiLeft_invariant (h : Invariant (blockAction U I V J) C) :
    Invariant (wordsAction U I) (choiLeft C) := by
  intro e
  ext x y : 1
  simp only [submatrix_apply,choiLeft,of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun M => M (x,z) (y,z)) (h (e,1))

omit [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem choi_output_invariant (h : Invariant (blockAction U I V J) C) (A : Sq (U → I)) :
    Invariant (wordsAction V J) (linearOfChoi C A) := by
  intro e
  ext x y : 1
  simp only [submatrix_apply,linearOfChoi,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun M => A a b * M (a,x) (b,y)) (h (1,e))

def sampledRows (X : ι → Sq (U → I)) (Y : ι → Sq (V → J))
    (D : Sq ((U → I) × (V → J))) : Prop :=
  onPairSamples (choiLeft D) 1 ∧ ∀ i, onPairSamples (linearOfChoi D (X i)) (Y i)

theorem choi_rows_iff_samples (X : ι → Sq I) (Y : ι → Sq J) {n m : ℕ}
    {D : Sq ((Fin n → I) × (Fin m → J))}
    (h : Invariant (blockAction (Fin n) I (Fin m) J) D) :
    ChoiRows (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) D ↔
      sampledRows (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) D := by
  have hi : Invariant (wordsAction (Fin n) I) (1 : Sq (Fin n → I)) :=
    fun _ => Matrix.submatrix_one_equiv _
  have ho (i : ι) : Invariant (wordsAction (Fin m) J) (tensorPowerMat (Y i) m) :=
    word_symmetry (Y i) m
  unfold sampledRows
  rw [← eq_iff_pair_samples (choiLeft_invariant h) hi]
  simp_rw [← fun i => eq_iff_pair_samples
    (choi_output_invariant h (tensorPowerMat (X i) n)) (ho i)]
  constructor
  · rintro ⟨left,out⟩
    exact ⟨Matrix.ext fun a b => (left a b).trans Matrix.one_apply.symm,
      fun i => Matrix.ext (out i)⟩
  rintro ⟨left,out⟩
  exact ⟨fun a b => (congrArg (fun M => M a b) left).trans Matrix.one_apply,
    fun i x y => congrArg (fun M => M x y) (out i)⟩

def reducedBlocks (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) : Prop :=
  ∃ z : ChoiLabel (Fin n) I (Fin m) J → ℂ,
    let D : Sq ((Fin n → I) × (Fin m → J)) := ∑ l, z l • indicatorBasis blockCounts l
    D.IsHermitian ∧ (orbitGram (indicatorBasis blockCounts) D).PosSemidef ∧
    sampledRows (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) D

theorem orbit_iff_reduced (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) :
    orbitBlocks X Y n m ↔ reducedBlocks X Y n m := by
  apply exists_congr
  intro z
  exact and_congr_right fun _ => and_congr_right fun _ =>
    choi_rows_iff_samples X Y (choi_sum_invariant z)

theorem plain_iff_reduced (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) :
    plainBlocks X Y n m ↔ reducedBlocks X Y n m :=
  (plain_iff_orbit X Y n m).trans (orbit_iff_reduced X Y n m)
end Equations
end QuantumCommon
