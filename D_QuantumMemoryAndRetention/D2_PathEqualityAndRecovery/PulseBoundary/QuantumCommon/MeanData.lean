import QuantumCommon.MeanBlock
import QuantumCommon.MeanTransport
import QuantumCommon.MeanInterval
import QuantumCommon.MeanFrame

/-! The operator inequality holds before taking any trace. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B V M : Sq I} {a b : I → ℝ} {s t : ℝ}
  {C D W N : Sq J} {c d : J → ℝ}

omit [DecidableEq I] in
theorem mean_enlarge {X Y : Sq I} (h : (fromBlocks A M M B).PosSemidef)
    (ha : (X-A).PosSemidef) (hb : (Y-B).PosSemidef) :
    (fromBlocks X M M Y).PosSemidef := by
  simpa only [blk,fromBlocks_add,sub_add_cancel,zero_add] using
    (blk_posSemidef ha hb).add h

theorem mean_edge_nonneg (x y s : ℝ) : 0 ≤ edgeSeg x y s := by
  unfold edgeSeg
  split
  · exact mul_nonneg (by grind) (exp_pos _).le
  · exact le_rfl

theorem mean_midpoint (V : Sq I) (hv : IsUnit V) (a b : I → ℝ) (s t : ℝ) :
    HasMean (operatorPath V a b s) (operatorPath V a b t) (1/2)
      (operatorPath V a b ((s+t)/2)) :=
  ⟨V,_,_,hv,fun _ => mean_edge_nonneg _ _ _,fun _ => mean_edge_nonneg _ _ _,
    rfl,rfl,(mean_path_mid V a b s t).symm⟩

open scoped MatrixOrder in
theorem path_data (T : Sq I →ₗ[ℂ] Sq J) (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : IsUnit W) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (ea : T (pairField V a) = pairField W c) (eb : T (pairField V b) = pairField W d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (operatorPath W c d s - T (operatorPath V a b s)).PosSemidef := by
  apply mean_interval (P := fun t =>
    (operatorPath W c d t - T (operatorPath V a b t)).PosSemidef) _ _ _ _ hs
  · have hcont : Continuous (fun t => operatorPath W c d t - T (operatorPath V a b t)) :=
      (operatorPath_continuous W c d).sub
        (T.continuous_of_finiteDimensional.comp (operatorPath_continuous V a b))
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const hcont
  · rw [operatorPath_start W hc,operatorPath_start V ha]
    exact short_map T hp ha hb rfl rfl hw hd ea eb
  · rw [operatorPath_end W c hd,operatorPath_end V a hb]
    exact short_map T hp hb ha rfl rfl hw hc eb ea
  · intro u v hu hv
    exact mean_block_max (mean_midpoint W hw c d u v)
      (hp _ (operatorPath_psd _ _ _ _)).1
      (mean_enlarge (operatorPath_transfer T hp V a b u v) hu hv)

theorem hasMean_data (T : Sq I →ₗ[ℂ] Sq J) (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (h : HasMean A B s M) (g : HasMean (T A) (T B) s N)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : (N - T M).PosSemidef := by
  obtain ⟨V,a,b,_,ha,hb,rfl,rfl,rfl⟩ := h
  obtain ⟨W,c,d,hw,hc,hd,ea,eb,rfl⟩ := g
  exact path_data T hp ha hb hw hc hd ea eb hs

open scoped MatrixOrder in
theorem hasMean_block_greatest (h : HasMean A B (1/2) M) :
    IsGreatest {X : Sq I | X.IsHermitian ∧ (fromBlocks A X X B).PosSemidef} M := by
  refine ⟨?_,fun X hX => Matrix.le_iff.mpr (mean_block_max h hX.1 hX.2)⟩
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := h
  refine ⟨(operatorPath_psd _ _ _ _).1,?_⟩
  have hh := operatorPath_transfer (LinearMap.id : Sq I →ₗ[ℂ] Sq I)
    (fun _ e => e) V a b 0 1
  simp only [LinearMap.id_apply,zero_add,operatorPath_start V ha,operatorPath_end V a hb] at hh
  exact mean_enlarge hh (mask_short hv ha hb rfl rfl).2.1 (mask_short hv hb ha rfl rfl).2.1
end QuantumCommon
