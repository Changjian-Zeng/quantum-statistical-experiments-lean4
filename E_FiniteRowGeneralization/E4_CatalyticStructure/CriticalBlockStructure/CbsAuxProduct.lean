import CbsBase
import CatRates

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert
open scoped Kronecker

variable {T I D G H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  {X : T → Sq I} {Y : T → Sq D} {K : T → Sq G} {L : T → Sq H}

/-- Choose a preimage of each column under the larger map. -/
private theorem factor_range {A B : Sq G}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ C : Sq G, A = B * C := by
  have hcol (j : G) : ∃ v, B.mulVecLin v = A.col j := by
    apply h
    exact ⟨Pi.single j 1, mulVec_single_one A j⟩
  choose v hv using hcol
  refine ⟨Matrix.of (fun i j => v j i), Matrix.ext_col_iff.mpr (fun j => ?_)⟩
  exact (hv j).symm

private theorem product_range_le {A B : Sq G} {P Q : Sq H}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin)
    (g : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    LinearMap.range (A ⊗ₖ P).mulVecLin ≤ LinearMap.range (B ⊗ₖ Q).mulVecLin := by
  obtain ⟨C,rfl⟩ := factor_range h
  obtain ⟨R,rfl⟩ := factor_range g
  rw [mul_kronecker_mul, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem product_same_range
    (h : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (g : ∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin)
    (i j : T) :
    LinearMap.range (K i ⊗ₖ L i).mulVecLin = LinearMap.range (K j ⊗ₖ L j).mulVecLin :=
  le_antisymm (product_range_le (h i j).le (g i j).le)
    (product_range_le (h j i).le (g j i).le)

omit [DecidableEq G] [DecidableEq H] in
theorem product_state {A : Sq G} {P : Sq H} (ha : IsQuantumState A) (hp : IsQuantumState P) :
    IsQuantumState (A ⊗ₖ P) :=
  ⟨ha.1.kronecker hp.1, by rw [trace_kronecker, ha.2, hp.2, one_mul]⟩

private theorem swap_aux {J G H : Type} (A : Sq J) (B : Sq G) (C : Sq H) :
    (A ⊗ₖ (B ⊗ₖ C)).submatrix ((Equiv.refl J).prodCongr (Equiv.prodComm H G))
      ((Equiv.refl J).prodCongr (Equiv.prodComm H G)) = A ⊗ₖ (C ⊗ₖ B) := by
  ext ⟨i,l,k⟩ ⟨j,q,p⟩
  exact congrArg (A i j * ·) (mul_comm (B k p) (C l q))

/-- Leave the first register intact and act on the second register. -/
theorem fixed_second {n m : ℕ} (h : fixedBlocks X Y L n m) (F : T → Sq G) :
    fixedBlocks X Y (fun i => F i ⊗ₖ L i) n m := by
  have he := (common_relabel_iff
    ((Equiv.refl (Fin n → I)).prodCongr (Equiv.prodComm G H))
    ((Equiv.refl (Fin m → D)).prodCongr (Equiv.prodComm G H))
    (fun i => tensorPowerMat (X i) n ⊗ₖ (L i ⊗ₖ F i))
    (fun i => tensorPowerMat (Y i) m ⊗ₖ (L i ⊗ₖ F i))).mp (arcSlackShift_aux h F)
  simpa only [fixedBlocks, Exact, swap_aux] using he

end CriticalBlockStructure
