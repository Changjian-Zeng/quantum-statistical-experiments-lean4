import NcFloorDecay
import NcManyRestrictHermitian

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D I U R ι κ : Type} [Fintype ι] [Fintype κ] [Fintype R] [Fintype U]
  [DecidableEq U] [DecidableEq R] {m : ℕ}

theorem floor_of_star [DecidableEq D] (T : Sq D →ₗ[ℂ] Sq I)
    (ht : ∀ X, T Xᴴ = (T X)ᴴ) : (choiOnPairs T).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a,i⟩ ⟨b,j⟩
  change (T (single b a 1))ᴴ i j = T (single a b 1) i j
  rw [← ht,conjTranspose_single,star_one]

theorem floor_channel_star [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
    (T : Sq D →ₗ[ℂ] Sq I) (ht : QCert.channel T) :
    ∀ X, T Xᴴ = (T X)ᴴ := by
  obtain ⟨L,hl⟩ := (channel_iff_kraus _).mp ht
  exact fun X => by rw [← hl,← hl,CPTPMap.apply_conjTranspose]

theorem floor_extend_hermitian (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (T : Super m U R Unit) (ht : QCert.channel (ActionMap T)) :
    (FloorChoi (ExtendSlots (LiftSlot Q h) T)).IsHermitian := by
  have hs := many_star Q h _ (floor_channel_star _ ht)
  rw [action_grid] at hs
  exact floor_choi_adj.mpr (floor_of_star _ hs)

theorem floor_weighted_hermitian (q : ι → ℝ) (p : ι → κ → ℝ) (E : ι → κ → Sq D)
    (he : ∀ i j, (E i j).IsHermitian) : (FloorWeighted q p E).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,fun i j => (he i j).eq]

theorem floor_mix_hermitian (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (hT : ∀ i j, QCert.channel (ActionMap (T i j))) :
    (choiOnPairs (ActionMap (FloorMix Q h γ q p T))).IsHermitian := by
  apply floor_choi_adj.mp
  rw [floor_mix_choi]
  exact ((floor_power_psd m U Q R hg.le (by linarith)).1.smul
    (by simp [IsSelfAdjoint])).sub (floor_weighted_hermitian q p _
      (fun i j => floor_extend_hermitian Q h _ (hT i j)))

theorem floor_mix_cp (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hT : ∀ i j, QCert.channel (ActionMap (T i j)))
    (ht : ∀ X, (ActionMap (FloorMix Q h γ q p T) X).trace = X.trace)
    {a : ℝ} (hm : 16 ≤ a*m) (hr : -Real.log (1-γ) ≤ a/8)
    (hd : |(∑ i, q i)-1| ≤ 2 * Real.exp (-a*m))
    (hq : ∑ i, |q i| ≤ 1 + 2*Real.exp (-a*m))
    (hp : ∀ i, ∑ j, p i j ≤ Real.exp (-a*m)) (h₀ : ∀ i j, 0 ≤ p i j)
    (hcost : ∀ i j, 0 < p i j →
      Nu (FloorRate (U ⊕ Q) γ) (T i j) ≤ Real.exp (a*m/4)) :
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap (FloorMix Q h γ q p T)) ∧
    QCert.channel (ActionMap (FloorMix Q h γ q p T)) ∧
    ∃ L : CPTPMap (Space m (U ⊕ Q) R) (Space m (U ⊕ Q) Unit), ∀ X,
      ActionMap (FloorMix Q h γ q p T) X =
        (1/2:ℝ) • ActionMap (FloorSuper m U Q R γ) X + (1/2:ℝ) • L.apply X := by
  have hh := floor_mix_hermitian Q h γ q p T hg hg' hT
  have hl := floor_mix_decay Q h γ q p T hg hg' hh hm hr hd hq hp h₀ hcost
  exact ⟨hl,floor_mix_channel Q h γ q p T hg hg' ht hl⟩

end NoncommutingTargetRates
