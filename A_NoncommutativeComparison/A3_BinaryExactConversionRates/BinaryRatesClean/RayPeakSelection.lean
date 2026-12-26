import PeakShift

noncomputable section
namespace RayForms
open Real Filter Topology
set_option maxHeartbeats 700000

structure PeakData (ψ : ℝ → ℝ) (N b D η C : ℝ) : Prop where
  hn : 0 < N
  hb : 0 < b
  hd : 0 < D
  he : 0 < η
  gap : 1 + C < D * (b / 4)^2
  cont : ContinuousOn ψ (Set.Ioo 0 1)
  pos : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < ψ x
  base : exp (η*N) ≤ ψ (exp (-N*b))
  top : ∀ x ∈ Set.Ioo (0:ℝ) 1, ψ x ≤ exp (C*N)

theorem peak_exists {ψ : ℝ → ℝ} {N b D η C : ℝ} (p : PeakData ψ N b D η C) :
    ∃ s : ℝ, PeakAt ψ N b D s ∧ s < b/4 ∧ exp (η*N) ≤ ψ (exp (N*(s-b))) := by
  let v (z : ℝ) := exp (N*(z-b))
  have maps : Set.MapsTo v (Set.Icc 0 (b/2)) (Set.Ioo 0 1) := by
    intro z hz
    exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg p.hn (by linarith [hz.2,p.hb]))⟩
  have cv : Continuous v := by unfold v; fun_prop
  have cl : ContinuousOn (fun z => log (ψ (v z))) (Set.Icc 0 (b/2)) :=
    (p.cont.comp cv.continuousOn maps).log (fun z hz => (p.pos _ (maps hz)).ne')
  have co : ContinuousOn (fun z => log (ψ (v z)) - D*N*z^2) (Set.Icc 0 (b/2)) :=
    cl.sub (by fun_prop)
  obtain ⟨s,hs,maxi⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (half_pos p.hb).le) co
  have peak : PeakAt ψ N b D s := ⟨hs.1,hs.2,fun _ lo hi => maxi ⟨lo,hi⟩⟩
  exact ⟨s,peak,peak_location p.hn p.hd peak (p.pos _ (maps hs)) p.base
    (p.top _ (maps hs)) p.gap p.he⟩

theorem peak_subsequence {ψ : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {b D η C : ℝ}
    (p : ∀ n, PeakData (ψ n) (N n) b D η C) :
    ∃ (s : ℕ → ℝ) (d : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, PeakAt (ψ n) (N n) b D (s n) ∧ s n < b/4 ∧
        exp (η*N n) ≤ ψ n (exp (N n*(s n-b)))) ∧
      Tendsto (fun n => 2*D*s (φ n)) atTop (𝓝 d) := by
  choose s peak lo hi using fun n => peak_exists (p n)
  have mem (n : ℕ) : s n ∈ Set.Icc 0 (b/4) := ⟨(peak n).lo,(lo n).le⟩
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq mem
  exact ⟨s,2*D*a,φ,hφ,fun n => ⟨peak n,lo n,hi n⟩,tendsto_const_nhds.mul ha⟩

end RayForms
#print axioms RayForms.PeakData
#print axioms RayForms.peak_exists
#print axioms RayForms.peak_subsequence
