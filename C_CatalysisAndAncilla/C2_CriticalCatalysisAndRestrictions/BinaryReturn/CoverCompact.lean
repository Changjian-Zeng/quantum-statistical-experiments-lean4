import CoverCommon
import CoverRows

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


def solves (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (W : Set ℝ) (s : ℝ → ℝ) (h r : ℝ) (T : Sector I O) :=
  T.regular W ∧ ∀ t ∈ segment, t ∈ W → Active X Y U V T (s t) h r t

def neighborhoods (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (s : ℝ → ℝ) (u : ℕ → ℝ) :=
  ∀ t ∈ segment, ∃ (W : Set ℝ) (r : ℝ), IsOpen W ∧ t ∈ W ∧ 0 < r ∧
    ∀ᶠ n in atTop, ∃ T, solves X Y U V W s (u n) r T

def globalTable (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (s : ℝ → ℝ) (h r : ℝ) (T : Sector I O) :=
  T.D.smooth ∧ T.A.smooth ∧ T.B.smooth ∧
    ∀ t ∈ segment, Active X Y U V T (s t) h r t

omit [DecidableEq O] in
theorem unite {W : K → Set ℝ} {T : K → Sector I O}
    (o : ∀ i, IsOpen (W i)) (cover : segment ⊆ ⋃ i, W i)
    (a : ∀ i, solves X Y U V (W i) s h r (T i)) :
    ∃ F, globalTable X Y U V s h r F := by
  obtain ⟨ρ,b⟩ := PartitionOfUnity.exists_isSubordinate isClosed_Icc W o cover
  refine ⟨combine ρ T,smooth_merge o b (fun i => (a i).1.1),
    smooth_merge o b (fun i => (a i).1.2.1),smooth_merge o b (fun i => (a i).1.2.2),?_⟩
  intro t ht
  have q (i : K) (u : ρ i t ≠ 0) := (a i).2 t ht (in_domain b u)
  refine ⟨combine_common q,combine_cap ht q,?_,?_⟩
  · exact merge_row (ρ:=ρ) (m:=fun i => (T i).m) (A:=fun i => (T i).A)
      ht (fun i u => (q i u).left)
  exact merge_row (ρ:=ρ) (m:=fun i => (T i).m) (A:=fun i => (T i).B)
    ht (fun i u => (q i u).right)

omit [DecidableEq O] in
theorem neighborhoods.globalize {u : ℕ → ℝ} (a : neighborhoods X Y U V s u) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∃ T, globalTable X Y U V s (u n) r T := by
  classical
  choose W d o mem dh p using (fun t : segment => a t t.property)
  have e : segment ⊆ ⋃ t, W t := fun t ht => Set.mem_iUnion.mpr ⟨⟨t,ht⟩,mem ⟨t,ht⟩⟩
  obtain ⟨F,f⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).elim_finite_subcover W o e
  have cov : segment ⊆ ⋃ i : F, W i.val := by
    intro t ht
    obtain ⟨i,hi,k⟩ := Set.mem_iUnion₂.mp (f ht)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,k⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cov (show (0:ℝ) ∈ segment from ⟨le_rfl,zero_le_one⟩))
  obtain ⟨i,_,l⟩ := Finset.exists_min_image Finset.univ (fun i : F => d i.val)
    ⟨j,Finset.mem_univ _⟩
  refine ⟨d i.val,dh i.val,?_⟩
  have g : ∀ᶠ n in atTop, ∀ k : F, ∃ T, solves X Y U V (W k.val) s (u n) (d k.val) T :=
    eventually_all.mpr fun k => p k.val
  filter_upwards [g] with n h
  choose T ht using h
  exact unite (T:=T) (fun k => o k.val) cov fun k =>
    ⟨(ht k).1,fun t b c => ((ht k).2 t b c).reduce (l k (Finset.mem_univ _))⟩

end FlagSplice
