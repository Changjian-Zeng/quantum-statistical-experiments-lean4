import QuantumCommon.AtSchatten
import QuantumCommon.AtEquiv
import QuantumCommon.AtAngleDpi
import QuantumCommon.AtForwardPin
import QuantumCommon.AtReturnSwap
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}

def AtCompare (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq O) (α β : ℕ) : Prop :=
  ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → β*atG Y u v ≤ α*atG Z u v

theorem atCompare_order {α β : ℕ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) :
    AtCompare Z Y α β ↔ AtOrder Z Y α β := by
  have hi := atValue_read hZ hx
  have hj := atValue_read hY hy
  constructor
  · intro h u v hu hv
    rw [hi.schatten hZ hu hv,hj.schatten hY hu hv]
    exact h u v hu hv
  · intro h u v hu hv
    rw [← hi.schatten hZ hu hv,← hj.schatten hY hu hv]
    exact h u v hu hv

theorem atCompare_supply [Nonempty O] {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β) :
    JdSupply Z (fun i => vecProj (jdGramRays t i)) Y α β ↔ AtCompare Z Y α β :=
  (atOrder_supply hZ hY hx hy ht hu ha hb).trans (atCompare_order hZ hY hx hy).symm

theorem atCompare_cofinal [Nonempty O] {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β) :
    AtCofinal Z (fun i => vecProj (jdGramRays t i)) Y α β ↔ AtCompare Z Y α β :=
  (atOrder_cofinal hZ hY hx hy ht hu ha hb).trans (atCompare_order hZ hY hx hy).symm

theorem atCompare_phase [Nonempty O] {H : Type} [Fintype H] [DecidableEq H]
    {z : Fin 2 → H → ℂ} {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β)
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (he : ‖star (z 0) ⬝ᵥ z 1‖ = t) :
    JdSupply Z (fun i => vecProj (z i)) Y α β ↔ AtCompare Z Y α β :=
  (atReturn_swap hz ht hu.le he).trans (atCompare_supply hZ hY hx hy ht hu ha hb)

theorem atG_dpi (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : Z 0 * Z 1 ≠ 0) (hy : Y 0 * Y 1 ≠ 0) (he : Exact Z Y)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    atG Y u v ≤ atG Z u v :=
  atAngle_dpi he (atG_read hZ hx) (atG_read hY hy) hu hv

theorem atG_band {D : Type} [Fintype D] {n : ℕ}
    {s : Fin 2 → Sq (Fin n → I)} {P : Fin 2 → D → Sq (Fin n → I)}
    {E : D → Sq (Fin n → I)} {a : Fin 2 → D → ℝ} {c : D → ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hx : Z 0 * Z 1 ≠ 0) (hn : 0 < n)
    (h : AtAngleTags (fcBlock Z n) s P E a c) :
    AtBand n (atG Z) (fun i g => (E g).trace.re*a i g) c :=
  atForward_pin hZ (atG_read hZ hx) hn h

end QuantumCommon
