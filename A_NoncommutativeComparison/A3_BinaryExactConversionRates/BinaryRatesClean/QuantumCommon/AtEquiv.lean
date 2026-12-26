import QuantumCommon.AtNec
import QuantumCommon.AtRate
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}

def AtOrder (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq O) (α β : ℕ) : Prop :=
  ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    β*atValue Y u v ≤ α*atValue Z u v

theorem atOrder_supply [Nonempty O] {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β) :
    JdSupply Z (fun i => vecProj (jdGramRays t i)) Y α β ↔ AtOrder Z Y α β := by
  have hx' := atValue_read hZ hx
  have hy' := atValue_read hY hy
  refine ⟨fun h => atRead_nec hZ hY hx' hy' ht hu.le ha hb ?_,
    atRead_supply hZ hY hx' hy' ht hu ha hb⟩
  intro N
  obtain ⟨m,hm,he⟩ := h (N+1) (by omega)
  exact ⟨N+1,m,by omega,by omega,hm,he⟩

theorem atOrder_cofinal [Nonempty O] {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β) :
    AtCofinal Z (fun i => vecProj (jdGramRays t i)) Y α β ↔ AtOrder Z Y α β := by
  refine ⟨fun h => atRead_nec hZ hY (atValue_read hZ hx) (atValue_read hY hy)
    ht hu.le ha hb h,fun h N => ?_⟩
  obtain ⟨m,hm,he⟩ := (atOrder_supply hZ hY hx hy ht hu ha hb).mpr h (N+1) (by omega)
  exact ⟨N+1,m,by omega,by omega,hm,he⟩

theorem atOrder_rate [Nonempty O]
    {a ρ K c L r : ℝ} {N d : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : Z 0 * Z 1 ≠ 0) (hT : Y 0 * Y 1 ≠ 0) (hg : AtOrder Z Y 1 1)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hρ : 0 ≤ ρ) (hu : ρ < 1)
    (hd : (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ))
    (hk : 1 ≤ K) (hc : 1 ≤ c) (hl : 1 ≤ L) (hr : 0 ≤ r) (ht : r*(a*N+log c) < a*N)
    (hw : ∀ m : ℕ, ∃ l : ℕ, m ≤ l ∧ JdRaw Z Y N (4^l) (4^l*N) ρ K (L*c^(4^l))) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have hY := atValue_read hy hT
  refine atRead_rate hx hy (atValue_read hx hX) hY ?_ ha h hρ hu hd hk hc hl hr ht hw
  intro u v hu' hv
  exact ⟨hY.nonneg hy hu' hv,by simpa using hg u v hu' hv⟩

end QuantumCommon
