import QuantumCommon.Sufficient
import RowCancellation

noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {I G J ι : Type} [Fintype I] [Fintype G] [Fintype J]
    {X : ι → Sq I} {K : ι → Sq G} {Y : ι → Sq J}

def returnSpace (X : ι → Sq I) (K : ι → Sq G) (i : ι) : Submodule ℂ (G → ℂ) :=
  ⨅ j, ⨅ _ : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin,
    LinearMap.range (K j).mulVecLin

theorem mem_returnSpace {i : ι} {v : G → ℂ} :
    v ∈ returnSpace X K i ↔ ∀ j,
      LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
        v ∈ LinearMap.range (K j).mulVecLin := by
  simp only [returnSpace,Submodule.mem_iInf]

theorem returnSpace_le (i : ι) :
    returnSpace X K i ≤ LinearMap.range (K i).mulVecLin :=
  fun _ h => mem_returnSpace.mp h i le_rfl

theorem returnSpace_mono {i j : ι}
    (h : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) :
    returnSpace X K i ≤ returnSpace X K j := by
  intro v hv
  exact mem_returnSpace.mpr fun k hk => mem_returnSpace.mp hv k (h.trans hk)

theorem returnSpace_eq {i j : ι} (h : X i = X j) :
    returnSpace X K i = returnSpace X K j := by
  unfold returnSpace
  rw [h]

/-- A finite family of incidence tests. Orthogonality refers to two possibly
different intersections of row supports. -/
def CoversSource (X : ι → Sq I) (K : ι → Sq G) : Prop :=
  ∀ A B, Crosses X A B → Crosses K A B

theorem common_covers {v : G → ℂ} (hv : v ≠ 0)
    (h : ∀ i, v ∈ LinearMap.range (K i).mulVecLin) : CoversSource X K :=
  fun _ _ _ => ⟨v,v,fun i _ => h i,fun i _ => h i,fun z => hv (dotProduct_star_self_eq_zero.mp z)⟩

def upperRows (X : ι → Sq I) (A : Set ι) : Set ι :=
  {j | ∃ i ∈ A, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin}

theorem crosses_upperRows {A B : Set ι} (h : Crosses X A B) :
    Crosses X (upperRows X A) (upperRows X B) := by
  obtain ⟨v,w,hv,hw,e⟩ := h
  refine ⟨v,w,?_,?_,e⟩
  · rintro j ⟨i,hi,t⟩
    exact t (hv i hi)
  · rintro j ⟨i,hi,t⟩
    exact t (hw i hi)

theorem covers_returnSpace (hc : CoversSource X K) (A B : Set ι) (h : Crosses X A B) :
    ∃ v w : G → ℂ, (∀ i ∈ A, v ∈ returnSpace X K i) ∧
      (∀ i ∈ B, w ∈ returnSpace X K i) ∧ star v ⬝ᵥ w ≠ 0 := by
  obtain ⟨v,w,hv,hw,e⟩ := hc _ _ (crosses_upperRows h)
  exact ⟨v,w,fun i hi => mem_returnSpace.mpr fun j hj => hv j ⟨i,hi,hj⟩,
    fun i hi => mem_returnSpace.mpr fun j hj => hw j ⟨i,hi,hj⟩,e⟩

theorem row_crosses_self (hx : ∀ i, IsQuantumState (X i)) (i : ι) :
    Crosses X {i} {i} := by
  have hn : X i ≠ 0 := by
    intro e
    have t := (hx i).2
    rw [e,trace_zero] at t
    exact zero_ne_one t
  have ne : LinearMap.range (X i).mulVecLin ≠ ⊥ := by
    rw [Ne,LinearMap.range_eq_bot]
    classical
    intro h
    apply hn
    apply Matrix.ext_of_mulVec_single
    intro j
    have t := LinearMap.congr_fun h (Pi.single j 1)
    simpa using t
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have h : InCommon X {i} v := fun j hj => (Set.mem_singleton_iff.mp hj).symm ▸ hv
  exact ⟨v,v,h,h,fun e => hz (dotProduct_star_self_eq_zero.mp e)⟩

theorem returnSpace_ne (hx : ∀ i, IsQuantumState (X i))
    (hc : CoversSource X K) (i : ι) : returnSpace X K i ≠ ⊥ := by
  obtain ⟨v,w,hv,_,hne⟩ := covers_returnSpace hc _ _ (row_crosses_self hx i)
  intro h
  have z := hv i (Set.mem_singleton i)
  rw [h,Submodule.mem_bot] at z
  exact hne (by simp [z])

theorem covers_product_ne (hx : ∀ i, IsQuantumState (X i))
    (hk : ∀ i, IsQuantumState (K i)) (hc : CoversSource X K)
    {i j : ι} (h : X i = X j) : K i * K j ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (returnSpace_ne hx hc i)
  have hi : v ∈ LinearMap.range (K i).mulVecLin := returnSpace_le i hv
  have hj : v ∈ LinearMap.range (K j).mulVecLin := returnSpace_le j (by rwa [← returnSpace_eq (K := K) h])
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  change K i *ᵥ a = v at ha
  change K j *ᵥ b = v at hb
  intro e
  apply hn
  apply dotProduct_star_self_eq_zero.mp
  calc
    star v ⬝ᵥ v = star (K i *ᵥ a) ⬝ᵥ (K j *ᵥ b) := by rw [ha,hb]
    _ = 0 := by rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
      (hk i).1.isHermitian.eq,Matrix.mulVec_mulVec,e]; simp

variable [Fintype ι] [DecidableEq I] [DecidableEq G]

theorem covers_iff_prepared_inside (hx : ∀ i, IsQuantumState (X i)) :
    CoversSource X K ↔ ∃ T : ι → Sq G, (∀ i, IsQuantumState (T i)) ∧ Prepared X T ∧
      ∀ i, LinearMap.range (T i).mulVecLin ≤ LinearMap.range (K i).mulVecLin := by
  constructor
  · intro h
    obtain ⟨T,ht,le,p⟩ := reserve_rows hx h
    exact ⟨T,ht,p,le⟩
  rintro ⟨T,ht,p,le⟩ A B hab
  obtain ⟨v,w,hv,hw,e⟩ := ((prepared_iff_tests hx ht).mp p).2.2 A B hab
  exact ⟨v,w,fun i hi => le i (hv i hi),fun i hi => le i (hw i hi),e⟩

variable [DecidableEq J]

/-- One compressed output per distinct input, with finite preparation. -/
theorem select_return (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (hc : CoversSource X K)
    (Φ : CPTPMap (I × G) (J × G))
    (h : ∀ i, Φ.apply (X i ⊗ₖ K i) = Y i ⊗ₖ K i)
    (g : ∀ i, ∃ T : Sq G, IsQuantumState T ∧
      LinearMap.range T.mulVecLin = returnSpace X K i ∧ Φ.apply (X i ⊗ₖ T) = Y i ⊗ₖ T) :
    ∃ T : ι → Sq G, (∀ i, IsQuantumState (T i)) ∧ Prepared X T ∧
      (∀ i, LinearMap.range (T i).mulVecLin = returnSpace X K i) ∧
      ∀ i, Φ.apply (X i ⊗ₖ T i) = Y i ⊗ₖ T i := by
  have eq (i j : ι) (e : X i = X j) : Y i = Y j :=
    row_overlap_cancel hx hy hk ⟨Φ,h⟩ (covers_product_ne hx hk hc e) e
  choose T ht hr he using g
  let select := fun z : Set.range X => Classical.choose z.property
  let pick := fun i => select ⟨X i,Set.mem_range_self i⟩
  have same (i) : X (pick i) = X i := Classical.choose_spec (Set.mem_range_self (f:=X) i)
  have agree (i j) (e : X i = X j) : pick i = pick j := congrArg select (Subtype.ext e)
  have r (i) : LinearMap.range (T (pick i)).mulVecLin = returnSpace X K i :=
    (hr (pick i)).trans (returnSpace_eq (same i))
  refine ⟨fun i => T (pick i),fun i => ht _,?_,r,?_⟩
  · apply prepare_of_tests hx (fun i => ht (pick i))
    refine ⟨fun i j e => congrArg T (agree i j e),?_,?_⟩
    · intro i j hij
      rw [r,r]
      exact returnSpace_mono hij
    · intro A B hab
      obtain ⟨v,w,hv,hw,e⟩ := covers_returnSpace hc A B hab
      exact ⟨v,w,fun i hi => (r i).symm ▸ hv i hi,fun i hi => (r i).symm ▸ hw i hi,e⟩
  · intro i
    have f := he (pick i)
    rw [same i,eq _ _ (same i)] at f
    exact f

end QuantumCommon
