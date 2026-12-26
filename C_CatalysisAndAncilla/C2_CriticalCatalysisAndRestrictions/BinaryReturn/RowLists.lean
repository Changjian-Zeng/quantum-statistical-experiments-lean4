import ListRate
import QuantumCommon.SupportChannel
import QuantumCommon.Control

noncomputable section
namespace RowLists
open QuantumCommon BlockDiagMemory Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder MatrixOrder ENNReal
set_option maxHeartbeats 1800000
variable {T A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem merge (M : J → CPMap A B) (h : ∑ j, (M j).krausSum = 1) :
    ∃ Φ : CPTPMap A B, ∀ R, Φ.apply R = ∑ j, (M j).apply R := by
  let e := Fintype.equivFin (Σ j, Fin (M j).krausLen)
  let Z := fun i : Σ j, Fin (M j).krausLen => (M i.1).kraus i.2
  let K := fun k => Z (e.symm k)
  have t : ∑ k, (K k)ᴴ * K k = 1 := by
    rw [← e.sum_comp]
    simp only [K,Equiv.symm_apply_apply,Fintype.sum_sigma]
    exact h
  refine ⟨⟨⟨_,K⟩,t⟩,fun R => ?_⟩
  change ∑ k, K k * R * (K k)ᴴ = _
  rw [← e.sum_comp]
  simp only [K,Equiv.symm_apply_apply,Fintype.sum_sigma]
  rfl

theorem controlled (M : J → CPTPMap A B) :
    ∃ Φ : CPTPMap (A × J) B, ∀ R S, Φ.apply (R ⊗ₖ S) = ∑ j, S j j • (M j).apply R := by
  let E := fun j : J => Matrix.single j j (1 : ℂ)
  have id (j : J) : (E j)ᴴ * E j = E j := by simp [E,Matrix.single_mul_single_same]
  have t : (∑ j, (weightedBranch (M j) (E j)).krausSum) = 1 := by
    simp_rw [weightedBranch_sum,id]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [E,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and]
    split_ifs <;> rfl
  obtain ⟨Φ,u⟩ := merge (fun j => weightedBranch (M j) (E j)) t
  refine ⟨Φ,fun R S => ?_⟩
  rw [u]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weightedBranch_apply,id]
  simp [E,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.single_apply,ite_and]

def Allowed (X : T → Matrix A A ℂ) (L : Set T) :=
  ∃ U V, Crosses X U V ∧ L = U ∪ V

def Family (X : T → Matrix A A ℂ) :=
  {L : Set T // Allowed X L ∧ ∀ M, Allowed X M → L ⊆ M → M ⊆ L}

variable [Fintype T]
open scoped Classical in
instance (X : T → Matrix A A ℂ) : Fintype (Family X) :=
  Fintype.ofFinite {L : Set T // Allowed X L ∧ ∀ M, Allowed X M → L ⊆ M → M ⊆ L}

omit [DecidableEq A] in
theorem extend {X : T → Matrix A A ℂ} {L : Set T} (h : Allowed X L) :
    ∃ j : Family X, L ⊆ j.val := by
  classical
  let C := Finset.univ.filter fun M : Set T => Allowed X M ∧ L ⊆ M
  have l : L ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,Set.Subset.rfl⟩
  obtain ⟨S,u,v⟩ := Finset.exists_max_image C (fun M => M.toFinset.card) ⟨L,l⟩
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp u).2
  refine ⟨⟨S,a,fun M m sm => ?_⟩,b⟩
  have k := v M (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,b.trans sm⟩)
  have e : S.toFinset = M.toFinset := Finset.eq_of_subset_of_card_le
    (by simpa using sm) k
  simpa using (show M.toFinset ⊆ S.toFinset by rw [e])

open scoped Classical
theorem report (X : T → Matrix A A ℂ) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ b : ℕ, 0 < b ∧ ∃ P : T → Matrix (Family X) (Family X) ℂ,
      Exact (fun i => tensorPowerMat (X i) b) P ∧
      (∀ i, (P i).trace = 1) ∧ ∀ i (j : Family X), i ∉ j.val → P i j j = 0 := by
  classical
  let D := fun i : T => diagonal (fun j : Family X => if i ∈ j.val then (1:ℂ) else 0)
  have h (U V : Set T) (g : Crosses X U V) : Crosses D U V := by
    obtain ⟨j,hj⟩ := extend (X:=X) (L:= U ∪ V) ⟨U,V,g,rfl⟩
    let e : Family X → ℂ := Pi.single j 1
    have he (i : T) (hi : i ∈ j.val) : e ∈ LinearMap.range (D i).mulVecLin := by
      refine ⟨e,?_⟩
      change D i *ᵥ e = e
      ext k
      by_cases hk : k = j
      · subst k
        simp [D,mulVec_diagonal,hi]
      simp [D,mulVec_diagonal,e,hk]
    exact ⟨e,e,fun i hi => he i (hj (.inl hi)),fun i hi => he i (hj (.inr hi)),
      by simp [e,dotProduct,Pi.single_apply]⟩
  obtain ⟨P,st,inc,b,hb,f⟩ := reserve_rows (Y:=D) hx h
  refine ⟨b,hb,P,f,fun i => (st i).2,fun i j hij => ?_⟩
  have d : P i *ᵥ Pi.single j 1 ∈ LinearMap.range (P i).mulVecLin :=
    ⟨Pi.single j 1,rfl⟩
  obtain ⟨v,hv⟩ := inc i d
  change D i *ᵥ v = _ at hv
  simpa [D,mulVec_diagonal,hij,Matrix.mulVec_single] using (congrFun hv j).symm

def task (X : T → Matrix A A ℂ) (Y : T → Matrix B B ℂ) (j : Family X) :=
  plainBlocks (fun i : j.val => X i) (fun i : j.val => Y i)

theorem blocks (X : T → Matrix A A ℂ) (Y : T → Matrix B B ℂ)
    (hx : ∀ i, IsQuantumState (X i)) :
    ∃ b : ℕ, 0 < b ∧ ∀ n m, (∀ j, task X Y j n m) → plainBlocks X Y (n+b) m := by
  classical
  obtain ⟨b,hb,P,ex,tr,supp⟩ := report X hx
  refine ⟨b,hb,fun n m u => ?_⟩
  unfold task plainBlocks Exact at u
  choose M hM using u
  let R := fun i => tensorPowerMat (X i) n
  let S := fun i => tensorPowerMat (Y i) m
  obtain ⟨Φ,hΦ⟩ := controlled M
  have e : Exact (fun i => R i ⊗ₖ P i) S := by
    refine ⟨Φ,fun i => ?_⟩
    rw [hΦ]
    calc
      _ = ∑ j, P i j j • S i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ j.val
        · exact congrArg (fun z => P i j j • z) (hM j ⟨i,hi⟩)
        simp [supp i j hi]
      _ = S i := by
        rw [← Finset.sum_smul]
        change (P i).trace • S i = S i
        rw [tr,one_smul]
  obtain ⟨Ψ,g⟩ := exact_trans (exact_kron (exact_id R) ex) e
  refine ⟨relabel (splitWord A n b) (Equiv.refl _) Ψ,fun i => ?_⟩
  dsimp only at g ⊢
  rw [tensor_split,relabel_apply,g i]
  rfl

theorem ordinary (X : T → Matrix A A ℂ) (Y : T → Matrix B B ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (plainBlocks X Y) = ⨅ j : Family X, asymptoticRateOf (task X Y j) := by
  obtain ⟨b,_,join⟩ := blocks X Y hx
  refine rate_transfer (fun j => plain_stable (fun i : j.val => X i) (fun i : j.val => Y i)
    (fun i => (hx i).2) (fun i => (hy i).2)) ?_ b join
  rintro n m ⟨Φ,h⟩ j
  exact ⟨Φ,fun i => h i⟩

end RowLists
