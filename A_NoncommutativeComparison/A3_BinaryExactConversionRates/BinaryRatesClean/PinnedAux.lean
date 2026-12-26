import ReturnAnchor
import MixedFull
import PositiveFactors

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

open JointGrid
variable {D O J L : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] {X : Sq D} {W : Sq O} {s η : ℝ}
    {Φ : CPTPMap (D × J) (O × J)} {A : L → Sq D} {B : L → Sq O} {w : L → ℝ}

def PinnedAux (X : Sq D) (W : Sq O) (A : L → Sq D) (B : L → Sq O) (w : L → ℝ) (t : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (H : Sq J) (M : L → Sq J) (Φ : CPTPMap (D × J) (O × J)), H.PosDef ∧
    (∀ i, (M i).PosDef) ∧ Φ.apply (X ⊗ₖ H) = W ⊗ₖ H ∧
    ∀ i, Full Φ (A i ⊗ₖ M i) (B i ⊗ₖ M i) (w i) t

theorem pinned_cost [Nonempty J] {H M : Sq J} (ha : IsQuantumState H) (ph : H.PosDef)
    (q : M.PosDef) (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (step : Full Φ (X ⊗ₖ M) (W ⊗ₖ M) s t) :
    ∃ c : ℝ, ∀ n : ℕ, Full (withAnchor Φ ha n)
      (tensorPowerMat X n) (tensorPowerMat W n) s (t*n+c) := by
  obtain ⟨N,m,pos⟩ := factor_label q ne
  obtain ⟨S,d,_,p,st,hd,_,em,_⟩ := joint_spectrum m m.posSemidef rfl
  rw [← em,mass_power p hd] at pos
  refine ⟨log (gauge s (M*H*Mᴴ))/s + log (∑ i,d i),fun n => ?_⟩
  have a := mixed_full ha ph q hu ne (tensorPowerMat X n)
  have b := repeat_full step hu n
  have c := drop_full p st hd hs hu ne (tensorPowerMat W n)
  rw [pos] at c
  rw [← add_assoc,add_comm (t*n)]
  exact (a.trans b).trans c

end AnchorLift
#print axioms AnchorLift.PinnedAux
#print axioms AnchorLift.pinned_cost
