import QuantumCommon.JdSquare
import QuantumCommon.JdSingle
import QuantumCommon.JdRepairCofinal
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- A family of finite certificates at the exact length used by the detector.
No bounds on the gaps between available packet ratios are required. -/
def JdRoute (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (a : ℝ) (n v : ℕ) (L : ℝ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
    (z : Fin 2 → F → ℂ), (∀ i, star (z i) ⬝ᵥ z i = 1) ∧
    JdCompressed Z Y z n v L ∧
    let N := n + (⌈log (1+L)/a⌉₊ + 1)
    ∀ c : ℕ, 0 < c → ∃ P M : ℕ, 0 < M ∧ c*M ≤ P ∧
      JdRepairSpectrum (fun i => fcBlock (fun j => vecProj (z j)) M i ⊗ₖ
        fcBlock Z (P*N) i) (fcBlock Y (P*v))

theorem jdRoute_finite {a L r : ℝ} {v : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hl : 0 ≤ L) (hc : JdRoute Z Y a n v L)
    (hr : 0 ≤ r) (ht : r*(↑(n + (⌈log (1+L)/a⌉₊ + 1)) : ℝ) < v) :
    (∃ x y : ℕ, 0 < x ∧ plainBlocks Z Y x y ∧ r < (y:ℝ)/x) ∧
      EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨F,_,_,_,z,hz,hg,hs⟩ := hc
  obtain ⟨c,hc,he⟩ := jdRatio hr ht
  obtain ⟨P,M,hm,hp,hb⟩ := hs c hc
  exact jdSingle hx hy hz ha h hl hg
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) le_rfl hb (by omega)
    ((Nat.mul_pos hc hm).trans_le hp) hr (jdRatio_wider hm hp hr (he M hm))

/-- All data except the source may be chosen after the detector. In particular
the ray and all auxiliary dimensions may vary along the subsequence. -/
theorem jdRoute_detect (hx : ∀ i, IsQuantumState (Z i))
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ {O : Type} [Fintype O] [DecidableEq O] {B : Fin 2 → Sq O}
      {D E F r : ℝ} {N : ℕ}, (∀ i, IsQuantumState (B i)) → 0 ≤ F →
      0 ≤ r → r*(a*N+D) < a*N →
      (∀ m : ℕ, ∃ q : ℕ, m ≤ q ∧ ∃ L : ℝ, 0 ≤ L ∧
        log (1+L) ≤ (q:ℝ)^2*D+q*E+F ∧ JdRoute Z B a (q^2*N) (q^2*N) L) →
      (∃ x y : ℕ, 0 < x ∧ plainBlocks Z B x y ∧ r < (y:ℝ)/x) ∧
        EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨a,ha,h⟩ := fcSample_detect hx h₀ h₁
  refine ⟨a,ha,?_⟩
  intro O _ _ B D E F r N hy hf hr ht hc
  obtain ⟨m,hm⟩ := exists_nat_gt (r*(E+F+2*a)/(a*N-r*(a*N+D)))
  obtain ⟨q,hq,L,hl,hL,hw⟩ := hc (m+1)
  have hg := (div_lt_iff₀ (sub_pos.mpr ht)).mp
    (hm.trans (Nat.cast_lt.mpr (show m < q by omega)))
  exact jdRoute_finite hx hy ha h hl hw hr
    (jdThreshold (N := N) ha hf hl hr (by omega : 0 < q) hg hL)

end QuantumCommon
