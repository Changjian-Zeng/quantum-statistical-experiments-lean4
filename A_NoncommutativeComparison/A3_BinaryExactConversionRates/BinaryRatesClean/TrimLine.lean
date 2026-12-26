import TrimPacket
import LineWeights

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable {P : L → Prop} {g : Packet {i // P i} → ℝ}

def selected (w : L → ℝ) (P : L → Prop) (i : {i // P i}) : ℝ := w i.val

theorem selected_open (hw : OpenPowers w) (P : L → Prop) : OpenPowers (selected w P) :=
  fun i => hw i.val

theorem trim_line (P : L → Prop) (w x : L → ℝ) :
    trim P (lineTest w x) = lineTest (selected w P) (selected x P) := rfl

theorem coeff_trim [DecidableEq L] (agree : ∀ X, f X = g (trim P X))
    (w : L → ℝ) (i : {i // P i}) : coeff (selected w P) g i = coeff w f i.val := by
  have e : selected (Pi.single i.val 1) P = Pi.single i (1:ℝ) := by
    funext j
    simp [selected,Pi.single_apply,Subtype.ext_iff]
  rw [coeff,coeff,agree,trim_line,e]

theorem coeff_outside [DecidableEq L] (hw : OpenPowers w)
    (rg : Reading (selected w P) g) (agree : ∀ X, f X = g (trim P X))
    (i : L) (hi : ¬ P i) : coeff w f i = 0 := by
  have e : selected (Pi.single i 1) P = fun _ => (0:ℝ) := by
    funext j
    have h : j.val ≠ i := fun t => hi (t ▸ j.property)
    simp [selected,h]
  rw [coeff,agree,trim_line,e,line_const (selected_open hw P) rg,log_exp]

def Few (w : L → ℝ) (P : L → Prop) : Prop :=
  ∀ i j, P i → P j → w i < 0 → w j < 0 → i = j

def Standard (w : L → ℝ) (P : L → Prop) : Prop :=
  (∀ i, 0 < w i → P i) ∧ Few w P

def CheckFamily (w : L → ℝ) (X Y : Packet L) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ f : Packet L → ℝ, Reading w f → p (f X) (f Y)

def CheckSubsets (w : L → ℝ) (X Y : Packet L) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ P : L → Prop, Standard w P →
    CheckFamily (selected w P) (trim P X) (trim P Y) p

theorem check_restrict {X Y : Packet L} {p : ℝ → ℝ → Prop} (h : CheckFamily w X Y p)
    (P : L → Prop) : CheckFamily (selected w P) (trim P X) (trim P Y) p :=
  fun _ r => h _ (pull_reading P r)

end SingleSign
#print axioms SingleSign.selected
#print axioms SingleSign.selected_open
#print axioms SingleSign.trim_line
#print axioms SingleSign.coeff_trim
#print axioms SingleSign.coeff_outside
#print axioms SingleSign.Few
#print axioms SingleSign.Standard
#print axioms SingleSign.CheckFamily
#print axioms SingleSign.CheckSubsets
#print axioms SingleSign.check_restrict
