import QuantumCommon.AdaptiveClipped

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

/-- A scalar sufficient condition. The existence of the three arrays is not asserted. -/
theorem adaptive_transfer (x y : Fin d → Fin d → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hpos : 0 < d) [DecidableRel (crossSparse (overlapSquares x y) (4096*(d:ℝ)))] :
    let W := crossSparse (overlapSquares x y) (4096*(d:ℝ))
    ∃ a b L R D, ∃ w : Fin d → Fin d → ℂ, AdaptiveParameters x y a b W L R D ∧
      let K := adaptiveBranch a b W D
      instrumentComplete K w ∧
      ∀ (p q : Fin d → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) → Antitone p → Antitone q →
      ∀ (I : Type) [Fintype I] (M : I → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
      ∀ (A B r : Fin d → Fin d → I → ℝ),
      (∀ i j, W i j → (∀ l, 0 ≤ A i j l) ∧ (∀ l, 0 ≤ B i j l) ∧
        (∀ l, A i j l * B i j l = (r i j l)^2) ∧ (∀ l, 0 ≤ r i j l) ∧
        (∑ l, r i j l) = ‖D i j‖) →
      (∀ u, 0 ≤ u → (∑ i, ∑ j, if W i j then
        cappedRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) ‖D i j‖
          (p i) (q j) (A i j) (B i j) (r i j) u else 0) ≤
          260*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u) →
      ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
      ∀ u, 0 ≤ u →
      readoutRisk (bornLaw (spectralState x p) K w V) (bornLaw (spectralState y q) K w V) u ≤
        12808*d*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u := by
  intro W
  obtain ⟨a,b,L,R,D,w,g,hk,h⟩ := adaptive_source x y hx hy nx ny hpos
  refine ⟨a,b,L,R,D,w,g,hk,?_⟩
  intro p q hp hq hd he I fi M hm hn A B r ht hc
  obtain ⟨hl,hr,_,_,hg⟩ := adaptive_balance W D g.mass
  have h₀ : 0 < 1/(16*(d:ℝ)) := by positivity
  have hh (i j : Fin d) : ∃ T : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Tᴴ * T = 1 ∧
      (W i j → ∀ u, 0 ≤ u →
        principalRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) (D i j) (p i) (q j) T u ≤
        cappedRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) ‖D i j‖
          (p i) (q j) (A i j) (B i j) (r i j) u) := by
    by_cases hw : W i j
    · obtain ⟨ha,hb,hc',hx',hy'⟩ := ht i j hw
      obtain ⟨T,hT,hh'⟩ := adaptive_clipped (A i j) (B i j) (r i j)
        (h₀.trans_le (hl i j)) (h₀.trans_le (hr i j)) (hg i j hw) ha hb hc' hx' hy'
      exact ⟨T,hT,fun _ u hu => hh' _ _ u (hp i) (hq j) hu⟩
    · obtain ⟨T,hT⟩ := trivial_readout I
      exact ⟨T,hT,fun h' => (hw h').elim⟩
  choose V hv hv' using hh
  refine ⟨V,hv,?_⟩
  intro u hu
  refine (h p q hp hq hd he I M hm hn _ V hv u hu).trans ?_
  have heq (v : ℝ) : 12808 * (d:ℝ) * v = 2 * (260*d*v) + 12288*d*v := by ring
  rw [heq]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (hc u hu)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact hv' i j ‹_› u hu
  · exact le_rfl

end QuantumCommon
