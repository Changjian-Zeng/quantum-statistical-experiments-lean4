import NxZeroJoin
import NxAlpha

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D
local notation "Fresh" => (Fin K → D)
local notation "Extra" => (Fin (2*g) → D)
local notation "All" => (Fresh × (W × Side) × Extra)
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem zero_stage (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i) (hu : 0 < μ) (hu' : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean P)
    (hc : AlphaSmall (Fintype.card D) (Fintype.card T) m K g (Fintype.card D ^ b) μ 0)
    (F : T → CPTPMap (Space m D Side) W) (hg : ∀ i, krausDegree g (F i).toCPMap)
    (hf : ∀ a k i, i ≠ a → let Z := RareProj (P i) m l ⊗ₖ Tens b (Y i)
      Tens m (P i) * (F a).kraus k * Z = (F a).kraus k * Z) :
    SuppliedAt P Y m l (K+b+2*g) (3*g) := by
  have hs : Fintype.card Side = Fintype.card D ^ b := by simp
  rw [← hs] at hc
  have hl : (Fintype.card T:ℝ) * (0:ℕ) ≤ μ * K / 2 := by
    rw [Nat.cast_zero,mul_zero]
    positivity
  have hd : ‖(1:Sq Fresh)-1‖ ≤ 0 := by simp
  obtain ⟨M,hm,hdg,hfix⟩ := (balance_from_exclusion P hp he hu' hμ hl
    (fun i => Tens K (Y i)) (fun i => zero_domain (hv i) K) P he
    (fun i => RareProj (P i) m l ⊗ₖ Tens b (Y i)) F hg hf 1 hd (by simp) hc).1 Y hv
  rw [one_kronecker_one] at hm
  exact zero_join hy ⟨M,hm⟩ hdg hfix

abbrev DropRow (a : T) := {i : T // i ≠ a}

theorem zero_step (hp : ∀ i, (P i)ᴴ = P i)
    (he : ∀ i, P i * P i = P i) (hy : ∀ i, IsQuantumState (Y i))
    (hv : ∀ i, P i * Y i = Y i) (hu : 0 < μ) (hu' : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean P)
    (hc : AlphaSmall (Fintype.card D) (Fintype.card T) m K g (Fintype.card D ^ b) μ 0)
    (h : ∀ a : T, SuppliedAt (fun i : DropRow a => P i.val)
      (fun i => Y i.val) m l b g) :
    SuppliedAt P Y m l (K+b+2*g) (3*g) := by
  choose F hg hf using fun a => zero_cut (h a)
  exact zero_stage hp he hy hv hu hu' hμ hc F hg (fun a k i hi => hf a k ⟨i,hi⟩)

end NoncommutingTargetRates
