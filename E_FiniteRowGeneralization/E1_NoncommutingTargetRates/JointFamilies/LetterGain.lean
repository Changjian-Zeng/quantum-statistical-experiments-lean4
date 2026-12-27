import LetterRows
import MixtureGrowth

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {σ : Sq I} {Y : ι → Sq I} {b : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem blend_limit (A S : Sq I) :
    Tendsto (fun g : ℝ => g • A + (1-g) • S) (𝓝[>] 0) (𝓝 S) := by
  have ht : Continuous (fun g : ℝ => g • A + (1-g) • S) := by fun_prop
  simpa using (ht.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto

variable [Fintype ι] [Nonempty I] [Nonempty ι]

theorem letter_step [DecidableEq ι] (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective Y) (hs : IsFaithfulState σ) :
    ∃ t : ℕ, ∃ g ∈ Set.Ioo (0:ℝ) 1, Exact (fun i => tensorPowerMat (Y i) t)
      (fun i => g • tensorPowerMat (Y i) (t+1) + (1-g) • tensorPowerMat σ (t+1)) := by
  obtain ⟨t,_,ht⟩ := faithful_preparation hy noisy_letter_faithful
    (fun i j h => congrArg _ (hi h))
  let U := tensorPowerMat σ (t+1)
  let Z (g : ℝ) (i : ι) := g • tensorPowerMat (Y i) (t+1) + (1-g) • U
  have hg : ∀ᶠ g in 𝓝[>] (0:ℝ), g ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hu : IsFaithfulState U := tensorPowerMat_isFaithfulState hs _
  have hn : ∀ᶠ g in 𝓝[>] (0:ℝ), Exact noisyLetter (Z g) := by
    refine letter_neighborhood hu.1 ?_ (fun i => blend_limit _ _)
    filter_upwards [hg] with g h i
    have p := mixture_state (tensorPowerMat_isQuantumState (hy i) (t+1))
      hu.isQuantumState h
    exact ⟨p.1.isHermitian,p.2⟩
  obtain ⟨g,hg',e⟩ := (hg.and hn).exists
  exact ⟨t,g,hg',exact_trans ht e⟩

theorem faithful_mixture_growth (hy : ∀ i, IsQuantumState (Y i)) (hs : IsFaithfulState σ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    ∃ n : ℕ, 0 < n ∧ plainBlocks Y (fun i => b • Y i + (1-b) • σ) n (n+1) := by
  classical
  let V : Set.range Y → Sq I := fun i => i.val
  have hv (i : Set.range Y) : IsQuantumState (V i) := by
    obtain ⟨_,j,rfl⟩ := i
    exact hy j
  obtain ⟨t,g,hg,step⟩ := letter_step hv (fun _ _ e => Subtype.ext e) hs
  obtain ⟨n,hn,Φ,hΦ⟩ := mixture_growth hv hs.isQuantumState hb t hg step
  exact ⟨n,hn,Φ,fun i => hΦ ⟨Y i,i,rfl⟩⟩

end QuantumCommon
