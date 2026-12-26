import PinnedAux
import NormalizeAux
import NetIndex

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

theorem remove_pinned [Finite L] (hw : OpenPowers w) (ht : t < η)
    (h : PinnedAux X W A B w t) :
    ∀ᶠ n : ℕ in atTop, ∃ Γ : CPTPMap (Fin n → D) (Fin n → O),
      Γ.apply (tensorPowerMat X n) = tensorPowerMat W n ∧
      ∀ i, Full Γ (tensorPowerMat (A i) n) (tensorPowerMat (B i) n) (w i) (η*n) := by
  obtain ⟨J,fj,dj,nj,H,M,Φ,p,q,a,step⟩ := h
  obtain ⟨T,ph,ha,eq⟩ := normalize_aux p a
  have all : ∀ᶠ n : ℕ in atTop, ∀ i, Full (withAnchor Φ ha n)
      (tensorPowerMat (A i) n) (tensorPowerMat (B i) n) (w i) (η*n) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨lo,hi,ne⟩ := hw i
    obtain ⟨c,act⟩ := pinned_cost ha ph (q i) lo hi ne (step i)
    filter_upwards [absorb_cost ht c] with n hc
    exact (act n).mono hc
  exact all.mono (fun n g => ⟨withAnchor Φ ha n,return_anchor ha eq n,g⟩)

abbrev WeakSlots (k : ℕ) := {s : ℝ // SignedNode (1/k) s}

def weakPower (k : ℕ) (l : WeakSlots k) : ℝ := l.val

theorem weak_finite {k : ℕ} (hk : 2 ≤ k) : Finite (WeakSlots k) := by
  let _ := slots_finite hk
  exact Finite.of_injective (fun l : WeakSlots k => ((1 : Fin 2),l) : WeakSlots k → Slots k)
    (fun _ _ a => congrArg Prod.snd a)

theorem weak_open {k : ℕ} (hk : 2 ≤ k) : OpenPowers (weakPower k) :=
  fun l => slots_open hk (1,l)

end AnchorLift
#print axioms AnchorLift.remove_pinned
#print axioms AnchorLift.WeakSlots
#print axioms AnchorLift.weakPower
#print axioms AnchorLift.weak_finite
#print axioms AnchorLift.weak_open
