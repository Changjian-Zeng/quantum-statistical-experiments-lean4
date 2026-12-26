import SampleScale
import SampleLaws

noncomputable section
namespace LieMemory
open MeasureTheory Metric BlockDiagMemory
open scoped Matrix.Norms.Frobenius

theorem sample_choice {d e : ℕ} (B : ℝ → Coordinates (2*e) → Space d) (a : ℝ)
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) (sep : SeparatedOn B 0 δ c)
    (meas : StronglyMeasurable B.uncurry) (st : ∀ t x, IsQuantumState (B t x)) :
    ∃ (u : ℕ) (N : ReadoutData d u) (A D q : ℝ),
      0 < D * (4*A/(c*q))^(2*e) ∧
      ∀ n m : ℕ, 0 < m → ∃ J : SampleRegion n m e B 0 δ A D q,
        ResolutionScale J N |a| c ∧ J.μ = centeredLaw (2*e) δ ∧ 2*J.τ ≤ 1 ∧
        J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ)) ∧
        16 * kernelSize * J.τ * (((n-m:ℕ):ℝ)*a) ≤ 1 := by
  obtain ⟨u,⟨N⟩⟩ := choose_readout d
  obtain ⟨hp,hm,⟨D,hD,hb⟩,_⟩ := centered_law (2*e) hd
  obtain ⟨A,q,hA,hq,h⟩ := sample_scale N a hd
  refine ⟨u,N,A,D,q,by positivity,?_⟩
  intro n m hm'
  obtain ⟨τ,r,ht,hw,ht',hr,hs,hq',sp,delay⟩ := h n m hm'
  obtain ⟨time,window⟩ := time_law ht
  let J : SampleRegion n m e B 0 δ A D q :=
    ⟨τ,r,ht,hw,hr,hs,hq',centeredLaw (2*e) δ,
      ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc τ (2*τ)),
      hp,time,hb,hm,window,meas,Filter.Eventually.of_forall (fun _ => st _ _)⟩
  exact ⟨J,⟨hm',abs_nonneg a,sp,sep,hc,hD.le,hq⟩,rfl,ht',rfl,delay⟩

end LieMemory
