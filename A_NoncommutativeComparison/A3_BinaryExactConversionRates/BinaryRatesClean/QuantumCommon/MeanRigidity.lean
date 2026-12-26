import QuantumCommon.MeanData
import QuantumCommon.MeanFrameReflect
import QuantumCommon.MeanBlockSpread
import QuantumCommon.MeanFrameUnique

/-! One equality of traces in the open interval forces equality
of operators over the entire closed interval for the same map. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B V M : Sq I} {a b : I → ℝ} {s t : ℝ}
  {C D W N : Sq J} {c d : J → ℝ}

open scoped MatrixOrder
theorem mean_path_reflection (T : Sq I →ₗ[ℂ] Sq J) (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : IsUnit W) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (ea : T (pairField V a) = pairField W c) (eb : T (pairField V b) = pairField W d)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (e : T (operatorPath V a b s) = operatorPath W c d s) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, T (operatorPath V a b t) = operatorPath W c d t := by
  apply mean_full_interval (P := fun t => T (operatorPath V a b t) = operatorPath W c d t) hs e
  intro u hu v hv hm
  have z := operatorPath_transfer T hp V a b u v
  rw [hm] at z
  exact le_antisymm (Matrix.le_iff.mpr (path_data T hp ha hb hw hc hd ea eb hv))
    (Matrix.le_iff.mpr (mean_reflect_le W hw c d u v
      (path_data T hp ha hb hw hc hd ea eb hu) z))

theorem mean_trace_reflect (T : PositiveTP I J)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (eq : commonProfile A B s = commonProfile (T.act A) (T.act B) s) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ M, HasMean A B t M → HasMean (T.act A) (T.act B) t (T.act M) := by
  obtain ⟨V,a,b,hv,hu,hw,rfl,rfl⟩ := exists_psd_pair ha hb
  obtain ⟨W,c,d,hW,hc,hd,ea,eb⟩ := exists_psd_pair (T.positive _ ha) (T.positive _ hb)
  have hle := path_data T.act T.positive hu hw hW hc hd ea eb (Set.Ioo_subset_Icc_self hs)
  have eq' : T.act (operatorPath V a b s) = operatorPath W c d s := by
    apply Eq.symm
    apply sub_eq_zero.mp
    apply hle.trace_eq_zero_iff.mp
    apply Complex.ext
    · rw [Matrix.trace_sub,T.trace_eq,Complex.sub_re,
        hasMean_trace ⟨W,c,d,hW,hc,hd,ea,eb,rfl⟩ (Set.Ioo_subset_Icc_self hs),
        hasMean_trace ⟨V,a,b,hv,hu,hw,rfl,rfl,rfl⟩ (Set.Ioo_subset_Icc_self hs)]
      exact sub_eq_zero.mpr eq.symm
    · exact (Complex.nonneg_iff.mp hle.trace_nonneg).2.symm
  intro u hU X hX
  have hx : X = operatorPath V a b u :=
    hasMean_unique hX ⟨V,a,b,hv,hu,hw,rfl,rfl,rfl⟩
  rw [hx,mean_path_reflection T.act T.positive hu hw hW hc hd ea eb hs eq' u hU]
  exact ⟨W,c,d,hW,hc,hd,ea,eb,rfl⟩

theorem mean_profile_rigid (T : PositiveTP I J)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (eq : commonProfile A B s = commonProfile (T.act A) (T.act B) s)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    commonProfile A B t = commonProfile (T.act A) (T.act B) t := by
  obtain ⟨X,hX⟩ := hasMean_exists ha hb t
  rw [← hasMean_trace (mean_trace_reflect T ha hb hs eq t ht X hX) ht,T.trace_eq]
  exact hasMean_trace hX ht |>.symm

end QuantumCommon
