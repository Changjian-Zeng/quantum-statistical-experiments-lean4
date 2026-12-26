import QuantumCommon.SingularPairPower

/-! Finite tensor assembly for a family with possibly different dimensions.
The recursive construction retains both rows and their exact dimension.
The empty product is the common one-dimensional state. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [DecidableEq ι] {I : ι → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem joint_tensor_finset (A B : (i : ι) → Sq (I i))
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) (T : Finset ι) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (C D : Sq J),
      IsQuantumState C ∧ IsQuantumState D ∧
      Fintype.card J = (∏ i ∈ T, Fintype.card (I i)) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile C D s =
        ∏ i ∈ T, commonProfile (A i) (B i) s := by
  induction T using Finset.induction_on with
  | empty =>
    have h : IsQuantumState (1 : Sq Unit) := ⟨PosSemidef.one,by simp⟩
    refine ⟨Unit,inferInstance,inferInstance,1,1,h,h,by simp,?_⟩
    intro s hs
    rw [Finset.prod_empty]
    exact profile_unit hs
  | @insert i T hi ih =>
    obtain ⟨J,f,d,C,D,hc,hd,hcard,hprof⟩ := ih
    refine ⟨I i × J,inferInstance,inferInstance,A i ⊗ₖ C,B i ⊗ₖ D,
      ⟨(ha i).1.kronecker hc.1,?_⟩,⟨(hb i).1.kronecker hd.1,?_⟩,?_,?_⟩
    · rw [trace_kronecker,(ha i).2,hc.2,one_mul]
    · rw [trace_kronecker,(hb i).2,hd.2,one_mul]
    · rw [Fintype.card_prod,hcard,Finset.prod_insert hi]
    · intro s hs
      rw [profile_tensor (ha i).1 (hb i).1 hc.1 hd.1 hs,hprof s hs,Finset.prod_insert hi]

theorem joint_tensor [Fintype ι] (A B : (i : ι) → Sq (I i))
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i)) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (C D : Sq J),
      IsQuantumState C ∧ IsQuantumState D ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile C D s = ∏ i, commonProfile (A i) (B i) s) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc (0:ℝ) 1)
        (commonRoot C D) := by
  obtain ⟨J,f,d,C,D,hc,hd,_,he⟩ := joint_tensor_finset A B ha hb Finset.univ
  refine ⟨J,f,d,C,D,hc,hd,he,?_⟩
  have eq : commonProfile C D '' Set.Icc (0:ℝ) 1 =
      (fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc (0:ℝ) 1 :=
    Set.image_congr (fun s hs => he s hs)
  rw [← eq]
  exact profile_min hc.1 hd.1

end QuantumCommon
