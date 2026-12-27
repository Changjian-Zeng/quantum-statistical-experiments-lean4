import FpcPrepare
import FpcRepeat

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I G D : Type} [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {K : T → Sq G} {Y : T → Sq D}

omit [Nonempty T] in
theorem reindex_cost (f : T → T) (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    {C : ℝ} (h : AuxiliaryCost K C) : ∃ C' : ℝ, AuxiliaryCost (K ∘ f) C' ∧ C' ≤ C := by
  obtain ⟨d,hd,hr,c,hc,rfl⟩ := h
  obtain ⟨e,he⟩ := domination_least (K := K ∘ f) (fun i => hk (f i))
    (fun i j => hs (f i) (f j))
  have hec : e ≤ c := he.2 ⟨hc.1.1,fun i j => hc.1.2 (f i) (f j)⟩
  refine ⟨Real.logb 2 d + Real.logb 2 e,⟨d,hd,fun i => hr (f i),e,he,rfl⟩,?_⟩
  exact add_le_add_right (Real.logb_le_logb_of_le (by norm_num)
    (lt_of_lt_of_le zero_lt_one he.1.1) hec) _

omit [Fintype T] in
theorem reindex_protocol (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    {f : T → T} (hf : ∀ i, X (f i) = X i)
    {n m : ℕ} (h : fixedBlocks X Y K n m) : fixedBlocks X Y (K ∘ f) n m := by
  have hh : CommonCatalytic (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) :=
    ⟨G,inferInstance,inferInstance,K,hk,hs,h⟩
  obtain ⟨L,_,_,A,ha,ht,he⟩ := common_compress hh
  have hz (i : T) : tensorPowerMat (Y (f i)) m = tensorPowerMat (Y i) m :=
    row_faithful_cancel (fun j => tensorPowerMat_isQuantumState (hx j) n)
      (fun j => tensorPowerMat_isQuantumState (hy j) m)
      (K := A) (fun j => ⟨ha j,ht j⟩) he (i := f i) (j := i) (by rw [hf])
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨Φ,fun i => ?_⟩
  simpa only [Function.comp_apply,hf,hz] using hΦ (f i)

/-- A single choice of representatives works for every auxiliary, every target
and every block. Constants are chosen before the auxiliary space. -/
theorem representative_preparation (hx : ∀ i, IsQuantumState (X i)) :
    ∃ (a b : ℝ) (f : T → T), 0 < a ∧ 0 < b ∧ (∀ i, X (f i) = X i) ∧
      (∀ i j, X i = X j → f i = f j) ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] {A : T → Sq L},
        (∀ i, IsQuantumState (A i)) → ∀ {c B : ℝ}, c ∈ dominationSet A → Real.logb 2 c ≤ B →
        Exact (fun i => tensorPowerMat (X i) ⌈a+b*B⌉₊) (A ∘ f) := by
  classical
  let S := Set.range X
  let u : ↥S → T := fun s => Classical.choose s.property
  let v : T → ↥S := Set.rangeFactorization X
  let _ : Nonempty ↥S := (Set.range_nonempty X).to_subtype
  let _ : Fintype ↥S := Fintype.ofFinite _
  have rep (s : ↥S) : X (u s) = s.val := Classical.choose_spec s.property
  have hi : Function.Injective (X ∘ u) := by
    intro s t e
    exact Subtype.ext ((rep s).symm.trans (e.trans (rep t)))
  obtain ⟨a,b,ha,hb,h⟩ := injective_preparation (fun i => hx (u i)) hi
  have same (i : T) : X (u (v i)) = X i := rep (v i)
  refine ⟨a,b,u ∘ v,ha,hb,same,fun i j e => congrArg u (show v i = v j from Subtype.ext e),?_⟩
  intro L _ _ A hA c B hc hB
  have hdom : c ∈ dominationSet (A ∘ u) := ⟨hc.1,fun i j => hc.2 (u i) (u j)⟩
  obtain ⟨Φ,hΦ⟩ := h (fun i => hA (u i)) hdom hB
  refine ⟨Φ,fun i => ?_⟩
  simpa only [Function.comp_apply,same] using hΦ (v i)

end LinearPreparation
