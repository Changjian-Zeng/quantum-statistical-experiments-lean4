import QuantumCommon.AtCompare
import QuantumCommon.AtReturnCheck
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}
theorem atPhysical (hx : ∀ i, IsQuantumState (Z i)) (hX : Z 0 * Z 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      {B : Fin 2 → Sq J} {N : ℕ} {ρ K c L r : ℝ},
      (∀ i, IsQuantumState (B i)) → B 0 * B 1 ≠ 0 → AtCompare Z B 1 1 →
      0 ≤ ρ → ρ < 1 → 1 ≤ K → 1 ≤ c → 1 ≤ L →
      0 ≤ r → r*(a*N+log c) < a*N →
      (∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧ JdRaw Z B N (4^l) (4^l*N) ρ K (L*c^(4^l))) →
      EventuallyFloor (plainBlocks Z B) r := by
  obtain ⟨a,ha,h⟩ := fcSample_detect hx h₀ h₁
  refine ⟨a,ha,?_⟩
  intro J _ _ _ B N ρ K c L r hy hY hc hρ hu hk hm hl hr ht hw
  obtain ⟨d,hd⟩ := jdFilter_angle hρ hu
  exact atOrder_rate hx hy hX hY ((atCompare_order hx hy hX hY).mp hc)
    ha h hρ hu hd hk hm hl hr ht hw

theorem atCompare_zero :
    let Z := fun i => vecProj (jdGramRays 1 i)
    let Y := fun i => vecProj (jdGramRays (1/2) i)
    (∀ i, IsQuantumState (Z i)) ∧ (∀ i, IsQuantumState (Y i)) ∧
    Z 0 = Z 1 ∧ Y 0 ≠ Y 1 ∧ Z 0 * Z 1 ≠ 0 ∧ Y 0 * Y 1 ≠ 0 ∧
    JdSupply Z (fun i => vecProj (jdGramRays 0 i)) Y 1 1 ∧ ¬ AtCompare Z Y 1 1 := by
  obtain ⟨hx,hy,hz,hw,ha,hb,hc,hd⟩ := atReturn_zero_check
  exact ⟨hx,hy,hz,hw,ha,hb,hc,fun h => hd ((atCompare_order hx hy ha hb).mp h)⟩

end QuantumCommon
