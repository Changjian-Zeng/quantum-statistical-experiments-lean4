import QuantumSpectral.UniformExtension

/-! For exponential rates a different common auxiliary state is permitted
for every pair of core rows. The actual upper test still ignores the
auxiliary register simultaneously for all rows. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {m k : ℕ} {S R : Set (Space m)} {U V : Set (Space (m*k))}

theorem auxiliary_image_positive (hs : ∀ X ∈ S, X.PosSemidef)
    (us : AuxiliaryImage S U) : ∀ X ∈ U, X.PosSemidef := by
  intro Z hZ
  obtain ⟨X,hX,A,ha,_,rfl⟩ := us Z hZ
  exact tensor_pair_positive (hs X hX) ha

variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr hs hr

theorem blockLoss_auxiliary_le (us : AuxiliaryImage S U) (vr : AuxiliaryImage R V)
    (nu : U.Nonempty) (nv : V.Nonempty) (d r : ℝ) (n : ℕ) :
    blockLoss U V d r n ≤ blockLoss S R d r n := by
  have pu : IsPositiveFamily (blockRows U d n) := by
    rw [← left_root_psd _ (auxiliary_image_positive hs us)]
    exact positive_left _ _
  have pv : IsPositiveFamily (blockRows V r n) := by
    rw [← right_root_psd _ (auxiliary_image_positive hr vr)]
    exact positive_right _ _
  exact Allows.loss_le pu pv (nu.image _) (nv.image _)
    (allows_auxiliary_up us vr d r n _ (block_optimal_psd ks kr ns nr hs hr d r n))

include cs cr

theorem local_auxiliary_hardest (ku : IsCompact U) (kv : IsCompact V)
    (us : AuxiliaryImage S U) (vr : AuxiliaryImage R V)
    (joint : ∀ X ∈ S, ∀ Y ∈ R, ∃ A : Space k,
      A.PosSemidef ∧ A.trace = 1 ∧ matTensor X A ∈ U ∧ matTensor Y A ∈ V)
    (d r : ℝ) :
    ∃ X ∈ U, ∃ Y ∈ V, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss U V d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 v) := by
  obtain ⟨x,y,v,p,q,_⟩ := uniform_hardest ks kr ns nr hs hr cs cr d r
  obtain ⟨A,ha,ta,hx,hy⟩ := joint x.val x.property y.val y.property
  have nu : U.Nonempty := ⟨_,hx⟩
  have nv : V.Nonempty := ⟨_,hy⟩
  have hu := auxiliary_image_positive hs us
  have hv := auxiliary_image_positive hr vr
  have lim : Tendsto (fun n : ℕ =>
      (blockLoss {matTensor x.val A} {matTensor y.val A} d r n)^(1/(n:ℝ))) atTop (𝓝 v) := by
    simp only [pair_auxiliary ha ta]
    exact p
  refine ⟨_,hx,_,hy,v,lim,tendsto_of_tendsto_of_tendsto_of_le_of_le lim q
    (blockRoot_pair_le_psd ku kv nu nv hu hv d r ⟨_,hx⟩ ⟨_,hy⟩) ?_,q⟩
  intro n
  exact Real.rpow_le_rpow (blockLoss_nonneg_psd ku kv nu nv hu hv d r n)
    (blockLoss_auxiliary_le ks kr ns nr hs hr us vr nu nv d r n) (by positivity)

theorem compact_auxiliary_formula {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space (m*k)} {Y : J → Space (m*k)}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (us : AuxiliaryImage S (range X)) (vr : AuxiliaryImage R (range Y))
    (joint : ∀ A ∈ S, ∀ B ∈ R, ∃ Z : Space k,
      Z.PosSemidef ∧ Z.trace = 1 ∧ matTensor A Z ∈ range X ∧ matTensor B Z ∈ range Y)
    (o : Bool) (r : ℝ) :
    compactRate X Y o r = (⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ∧
      ∃ i j, compactRate X Y o r = hoeffding (X i) (Y j) r := by
  have hx := forall_mem_range.mp (auxiliary_image_positive hs us)
  have hy := forall_mem_range.mp (auxiliary_image_positive hr vr)
  have e : compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
    refine uniform_formula kx ky hx hy (fun d t => ?_) o r
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,v,h,l,_⟩ :=
      local_auxiliary_hardest ks kr ns nr hs hr cs cr kx ky us vr joint d t
    exact ⟨i,j,v,h,l⟩
  obtain ⟨i,j,h⟩ := hoeffding_minimum kx ky hx hy r
  exact ⟨e,i,j,e.trans h⟩

end QuantumSpectral

#print axioms QuantumSpectral.auxiliary_image_positive
#print axioms QuantumSpectral.blockLoss_auxiliary_le
#print axioms QuantumSpectral.local_auxiliary_hardest
#print axioms QuantumSpectral.compact_auxiliary_formula
