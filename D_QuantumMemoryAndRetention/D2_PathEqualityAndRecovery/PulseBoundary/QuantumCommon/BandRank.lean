import QuantumCommon.BandTrial

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


theorem band_rank (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q u v : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < u ∧ 0 < v ∧
    u^2+v^2=1 ∧ ∀ (n m k : ℕ) (d w H D s M c z : ℝ),
    0 < n → 0 < m → (m:ℝ)+d=n → 0 ≤ d → 0 < w →
    1 ≤ D → 0 < s → w ≤ D*(1+d) →
    H = 1/4 * min (n/w^2) (Real.sqrt (n*w)) →
    0 < M → 0 < c → 1 ≤ k →
    ∃ a : ℕ, ∃ t : Fin a → ℝ, bandGrid z H s w t ∧
    ∀ ε : Bool → ℝ, (M < n/w^3 → bandPlan n m p q u v t (s*w) c ε) →
      spinOriginal X Y hx hy n m k ε →
        bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨p,q,u,v,hp,hp',hq,hq',hu,hv,hc,h⟩ := spin_threshold X Y hx hy hX hY hne
  refine ⟨p,q,u,v,hp,hp',hq,hq',hu,hv,hc,?_⟩
  intro n m k d w H D s M c z hn hm he hd hw hD hs hwd hH hM hpos hk
  obtain ⟨a,t,hg,hb⟩ := h n m k d w H D s M c z (by exact_mod_cast hn) he hd hw hD hs hwd hH hM hpos hk
  refine ⟨a,t,hg,?_⟩
  intro ε hpure hε
  obtain ⟨L,_,hf,_,hnear,hcon⟩ := hb ε hε
  exact hcon (fun hgate => band_trial L hp hp' hq hq' hc hn hm hpos hf hnear (hpure hgate))

end QuantumCommon
