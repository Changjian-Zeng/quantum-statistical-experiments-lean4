import NcFloorWeighted

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {U R ι κ : Type} [Fintype ι] [Fintype κ] [Fintype R] [Fintype U]
  [DecidableEq U] [DecidableEq R] {m : ℕ}

theorem floor_mix_estimate (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    {a b f : ℝ} (hq : ∑ i, |q i| ≤ a) (hp : ∀ i, ∑ j, p i j ≤ b)
    (h₀ : ∀ i j, 0 ≤ p i j) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hT : ∀ i j, 0 < p i j → Nu (FloorRate (U ⊕ Q) γ) (T i j) ≤ f) :
    ∃ C E : Sq (FloorIndex m (U ⊕ Q) R),
      C*Cᴴ = FloorChoi (FloorSuper m U Q R γ) ∧
      FloorChoi (FloorMix Q h γ q p T) =
        (∑ i, q i) • FloorChoi (FloorSuper m U Q R γ) - C*E*Cᴴ ∧
      ‖E‖ ≤ a * (b * (((1-γ)⁻¹)^m * f)) := by
  obtain ⟨C,hC,hc⟩ := floor_relative m Q R h hg hg'
  choose E he hn using fun i j => hc (T i j)
  have hg₀ : 0 < 1-γ := by linarith
  refine ⟨C,FloorWeighted q p E,hC,?_,floor_combo_bound E q p hq hp h₀ hb
    (by positivity) (fun i j h' => (hn i j).trans
      (mul_le_mul_of_nonneg_left (hT i j h') (by positivity)))⟩
  rw [floor_mix_choi,floor_weight_sandwich]
  simp only [he]

theorem floor_mix_lower (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hh : (choiOnPairs (ActionMap (FloorMix Q h γ q p T))).IsHermitian)
    {a b f : ℝ} (hq : ∑ i, |q i| ≤ a) (hp : ∀ i, ∑ j, p i j ≤ b)
    (h₀ : ∀ i j, 0 ≤ p i j) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hT : ∀ i j, 0 < p i j → Nu (FloorRate (U ⊕ Q) γ) (T i j) ≤ f)
    (hsize : a * (b * (((1-γ)⁻¹)^m * f)) ≤ (∑ i, q i) - 1/2) :
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap (FloorMix Q h γ q p T)) := by
  obtain ⟨C,E,hc,he,hn⟩ := floor_mix_estimate Q h γ q p T hg hg' hq hp h₀ hb hf hT
  exact floor_lower hc he hh (hn.trans hsize)

theorem floor_mix_channel (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit)
    (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (ht : ∀ X, (ActionMap (FloorMix Q h γ q p T) X).trace = X.trace)
    (hl : (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap (FloorMix Q h γ q p T))) :
    QCert.channel (ActionMap (FloorMix Q h γ q p T)) ∧
    ∃ L : CPTPMap (Space m (U ⊕ Q) R) (Space m (U ⊕ Q) Unit), ∀ X,
      ActionMap (FloorMix Q h γ q p T) X =
        (1/2:ℝ) • ActionMap (FloorSuper m U Q R γ) X + (1/2:ℝ) • L.apply X := by
  let : Nonempty U := ⟨h⟩
  exact ⟨floor_cp_from_lower (floor_power_psd m U Q R hg.le (by linarith)) (by norm_num) hl ht,
    floor_residual_half hl (floor_super_trace m U Q R γ) ht⟩

end NoncommutingTargetRates
