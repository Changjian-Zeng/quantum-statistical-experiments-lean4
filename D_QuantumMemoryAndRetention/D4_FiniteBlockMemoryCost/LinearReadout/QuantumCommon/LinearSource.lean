import QuantumCommon.AdaptiveMain
import QuantumCommon.AdaptiveBoundFrames
import QuantumCommon.LinearMany

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

/-- The encoding is chosen before the ordered weights and the test. -/
theorem linear_source (x y : Fin d → Fin d → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hpos : 0 < d) [DecidableRel (crossSparse (overlapSquares x y) (4096*(d:ℝ)))] :
    let W := crossSparse (overlapSquares x y) (4096*(d:ℝ))
    ∃ a b L R D, ∃ w : Fin d → Fin d → ℂ, AdaptiveParameters x y a b W L R D ∧
      let K := adaptiveBranch a b W D
      instrumentComplete K w ∧
      ∀ (p q : Fin d → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) → Antitone p → Antitone q →
      linearReadout (spectralState x p) (spectralState y q) K w := by
  intro W
  obtain ⟨a,b,L,R,D,w,g,hk,h⟩ := adaptive_source x y hx hy nx ny hpos
  refine ⟨a,b,L,R,D,w,g,hk,?_⟩
  intro p q hp hq hd he
  refine ⟨hk,?_⟩
  intro I fi M hm hn
  obtain ⟨x',y',hhx,hhy,hP,hQ,hD⟩ := adaptive_bound_frames x y p q hx hy hp hq hd he g
  obtain ⟨A,B,r,ht,hc⟩ :=
    adaptive_main x' y' p q hhx hhy hP hQ hp hq M hm hn W D hD g.mass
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
  have heq (v : ℝ) : 12424 * (d:ℝ) * v = 2 * (68*d*v) + 12288*d*v := by ring
  rw [heq]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (hc u hu)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact hv' i j ‹_› u hu
  · exact le_rfl


theorem linear_mixed {d : ℕ} (hd : 0 < d) {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    ∃ K : Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ, ∃ w, linearReadout P Q K w := by
  classical
  obtain ⟨x,p,hx,nx,hp',hs,hP⟩ := ordered_state hp
  obtain ⟨y,q,hy,ny,hq',ht,hQ⟩ := ordered_state hq
  obtain ⟨a,b,L,R,D,w,_,_,h⟩ := linear_source x y hx hy nx ny hd
  rw [← hP,← hQ]
  exact ⟨_,w,h p q hp' hq' hs ht⟩

end QuantumCommon
