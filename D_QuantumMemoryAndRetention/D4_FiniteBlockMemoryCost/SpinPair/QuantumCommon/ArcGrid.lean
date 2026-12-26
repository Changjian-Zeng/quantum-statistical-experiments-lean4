import QuantumCommon.BandTestRank
import QuantumCommon.ArcMinimax

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def arcBasis (X Y : Matrix (Fin 2) (Fin 2) ℂ) (p q c s : ℝ) : Prop :=
  ∃ W : Matrix (Fin 2) (Fin 2) ℂ, Wᴴ * W = 1 ∧ X = W * spinDiag p 1 * Wᴴ ∧
    Y = W * (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) * Wᴴ

theorem arc_grid (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) {p q u v : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : u^2+v^2=1) (hxy : arcBasis X Y p q u v)
    (n m k : ℕ) (d w H D s M c z : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hd : 0 ≤ d) (hw : 0 < w) (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hpos : 0 < c) (hk : 1 ≤ k) :
    ∃ a : ℕ, ∃ t : Fin a → ℝ, bandGrid z H s w t ∧
    ∀ ε : Bool → ℝ, (M < n/w^3 → bandPlan n m p q u v t (s*w) c ε) →
      spinOriginal X Y hx hy n m k ε →
        bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  obtain ⟨W,hW,h₁,h₂⟩ := hxy
  have h := spin_pair_change hW hc h₁ h₂
  have ht := spin_pair_rows_state hp.le hp'.le hq.le hq'.le hc
  obtain ⟨a,t,hg,hb⟩ := spin_grid n m k z (by exact_mod_cast hn) hd hw hD hs hwd hH hM hpos hk
  refine ⟨a,t,hg,?_⟩
  intro ε hpure hε
  have he := (spin_original_iff X Y hx hy n m k ε).trans
    ((spin_pair_task h ε).trans ((spin_local_iff _ _ _ (ht n) (ht m)).trans spin_cap))
  obtain ⟨L,hr,hf,hcover⟩ := he.mp hε
  have hnear := fun i => spin_spread_near L _ _ hf (ht n i) (ht m i) (hcover i)
  exact hb L hr hf (fun hgate =>
    band_trial L hp hp' hq hq' hc hn hm hpos hf hnear (hpure hgate))

end QuantumCommon
