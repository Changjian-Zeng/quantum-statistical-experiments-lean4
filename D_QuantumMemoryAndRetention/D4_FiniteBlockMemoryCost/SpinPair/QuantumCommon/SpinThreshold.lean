import QuantumCommon.SpinGrid

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


set_option maxHeartbeats 1600000 in
theorem spin_threshold (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q u v : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < u ∧ 0 < v ∧
    u^2+v^2=1 ∧ ∀ (n m k : ℕ) (d w H D s M c z : ℝ),
    0 < (n:ℝ) → (m:ℝ)+d=n → 0 ≤ d → 0 < w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) →
    H = 1/4 * min (n/w^2) (Real.sqrt (n*w)) →
    0 < M → 0 < c → 1 ≤ k →
    ∃ a : ℕ, ∃ t : Fin a → ℝ, bandGrid z H s w t ∧
    ∀ ε : Bool → ℝ, spinOriginal X Y hx hy n m k ε →
      ∃ L : SpinPieces n m (spinCap n m),
      (∀ b t j, (L b t j).rank ≤ k) ∧
      (∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) ∧
      (∀ i, spinCover (spinProcess L (spinPairRows p q u v n i))
        (spinPairRows p q u v m i) (ε i)) ∧
      (∀ i, spinNear (waveChannel (spinSpread L) (blockDiagonal' (spinPairRows p q u v n i)))
        (blockDiagonal' (spinPairRows p q u v m i)) (ε i)) ∧
      ((M < n/w^3 → spinTrial L t (s*w) c) →
        bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ)) := by
  obtain ⟨p,q,u,v,hp,hp',hq,hq',hu,hv,hc,h⟩ := spin_pair_interior_finite X Y hx hy hX hY hne
  refine ⟨p,q,u,v,hp,hp',hq,hq',hu,hv,hc,?_⟩
  intro n m k d w H D s M c z hn _hlen hd hw hD hs hwd hH hM hpos hk
  obtain ⟨a,t,hg,hb⟩ := spin_grid n m k z hn hd hw hD hs hwd hH hM hpos hk
  refine ⟨a,t,hg,?_⟩
  intro ε hε
  obtain ⟨L,hr,hf,he⟩ := (h n m k ε).mp hε
  have ht := spin_pair_rows_state hp.le hp'.le hq.le hq'.le hc
  exact ⟨L,hr,hf,he,fun i => spin_spread_near L _ _ hf (ht n i) (ht m i) (he i),hb L hr hf⟩

end QuantumCommon
