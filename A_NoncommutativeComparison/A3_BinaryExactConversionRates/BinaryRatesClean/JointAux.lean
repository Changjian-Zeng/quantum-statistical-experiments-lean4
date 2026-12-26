import FullEnds
import SlotRepeat
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open Filter
variable {D O J L : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] {X : Sq D} {Y : Sq O} {s t η : ℝ}
    {Φ : CPTPMap (D × J) (O × J)} {A : L → Sq D} {B : L → Sq O} {w : L → ℝ}

def SingleAux (A : L → Sq D) (B : L → Sq O) (w : L → ℝ) (t : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (M : L → Sq J) (Φ : CPTPMap (D × J) (O × J)), (∀ i, (M i).PosDef) ∧
    ∀ i, Full Φ (A i ⊗ₖ massPower (M i) (-w i/2))
      (B i ⊗ₖ massPower (M i) (-w i/2)) (w i) t

def releaseAux (Φ : CPTPMap (D × J) (O × J)) (j : J) (n : ℕ) :
    CPTPMap (Fin n → D) (Fin n → O) :=
  (partialChannel (Fin n → O) J).comp ((iterateAux Φ n).comp (prep (Fin n → D) j))

theorem aux_cost [Nonempty J] {M : Sq J} (hp : M.PosDef)
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) (j : J)
    (step : Full Φ (X ⊗ₖ massPower M (-s/2)) (Y ⊗ₖ massPower M (-s/2)) s t) :
    ∃ c : ℝ, ∀ n : ℕ, Full (releaseAux Φ j n)
      (tensorPowerMat X n) (tensorPowerMat Y n) s (t*n+c) := by
  obtain ⟨S,d,_,p,st,hd,_,em,_⟩ := joint_spectrum hp hp.posSemidef rfl
  rw [← em,mass_power p hd] at step
  let Z := binEval S (fun i => d i ^ (-s/2))
  have ha : 0 < ((Zᴴ*Z) j j).re := prep_pos p hd s j
  refine ⟨log ((Zᴴ*Z) j j).re / s + log (∑ i, d i),fun n => ?_⟩
  have a := prep_full j ha hu ne (tensorPowerMat X n)
  have b := repeat_full step hu n
  have c := drop_full p st hd hs hu ne (tensorPowerMat Y n)
  rw [← add_assoc,add_comm (t*n)]
  exact (a.trans b).trans c

theorem absorb_cost (ht : t < η) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, t*n+c ≤ η*n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(η-t))
  filter_upwards [eventually_ge_atTop k] with n hn
  have b := (div_lt_iff₀ (sub_pos.mpr ht)).mp (hk.trans_le (Nat.cast_le.mpr hn))
  linarith

def OpenPowers (w : L → ℝ) : Prop := ∀ i, -1 < w i ∧ w i < 1 ∧ w i ≠ 0

def LargePowers (A : L → Sq D) (B : L → Sq O) (w : L → ℝ) (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ Γ : CPTPMap (Fin n → D) (Fin n → O),
    ∀ i, Full Γ (tensorPowerMat (A i) n) (tensorPowerMat (B i) n) (w i) (η*n)

theorem remove_aux [Finite L] (hw : OpenPowers w) (ht : t < η) (h : SingleAux A B w t) :
    LargePowers A B w η := by
  obtain ⟨J,fj,dj,nj,M,Φ,mp,step⟩ := h
  let j := Classical.choice nj
  have all : ∀ᶠ n : ℕ in atTop, ∀ i, Full (releaseAux Φ j n)
      (tensorPowerMat (A i) n) (tensorPowerMat (B i) n) (w i) (η*n) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨lo,hi,ne⟩ := hw i
    obtain ⟨c,act⟩ := aux_cost (mp i) lo hi ne j (step i)
    filter_upwards [absorb_cost ht c] with n hc
    exact (act n).mono hc
  exact all.mono (fun n a => ⟨releaseAux Φ j n,a⟩)

end JointGrid
#print axioms JointGrid.SingleAux
#print axioms JointGrid.releaseAux
#print axioms JointGrid.aux_cost
#print axioms JointGrid.absorb_cost
#print axioms JointGrid.OpenPowers
#print axioms JointGrid.LargePowers
#print axioms JointGrid.remove_aux
