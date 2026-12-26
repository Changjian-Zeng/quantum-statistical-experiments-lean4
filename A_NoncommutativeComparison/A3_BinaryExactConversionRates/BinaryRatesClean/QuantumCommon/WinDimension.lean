import QuantumCommon.WinNecessary
import QuantumCommon.WinNormTable
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {J : Matrix U Unit ℂ} {B : Sq V} {L : Matrix V Unit ℂ} {m d : ℕ}

/-- At dimension d, C is returned independently, and its two rows must
    have positive overlap. When pure=true only its anchor must be pure. -/
def WinReturn (A : Sq U) (J : Matrix U Unit ℂ) (B : Sq V) (L : Matrix V Unit ℂ)
    (pure : Bool) (d : ℕ) : Prop :=
  ∃ D S : Sq (Fin d), IsQuantumState D ∧ IsQuantumState S ∧ 0 < (S*D).trace.re ∧
    (pure = true → S*S=S) ∧
    Exact (fun i : Fin 2 => ![A,J*Jᴴ] i ⊗ₖ ![D,S] i)
      (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)

theorem winReturn_forget (h : WinReturn A J B L true d) : WinReturn A J B L false d := by
  obtain ⟨D,S,hd,hs,hp,_,he⟩ := h
  exact ⟨D,S,hd,hs,hp,by simp,he⟩

theorem winReturn_bound (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (h : WinReturn A J B L false d) : ∃ m, m ≤ d^2 ∧ WinTable A J B L m := by
  obtain ⟨D,S,hd,hs,hp,_,he⟩ := h
  simpa only [Fintype.card_fin] using winMixed_necessary ha hb hj hl hs.1 hd.1 hp he

theorem winReturn_pure_bound (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (h : WinReturn A J B L true d) : ∃ m, m ≤ d ∧ WinTable A J B L m := by
  obtain ⟨D,S,hd,hs,hp,hss,he⟩ := h
  simpa only [Fintype.card_fin] using winPure_necessary ha hb hj hl hs.1 hd.1 hp (hss rfl) he

theorem winTable_realize (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (h : WinTable A J B L m) :
    WinReturn A J B L true m := by
  obtain ⟨hm,a,w,ht⟩ := h
  have hn : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hs := winNormAux_states ht.pos ht.weight
  refine ⟨winNormAux a w 0,winNormAux a w 1,hs 0,hs 1,?_,fun _ => winNormAux_pure a ht.weight,?_⟩
  · rw [trace_mul_comm]
    exact winNormAux_overlap ht.pos ht.weight
  · rw [show ![winNormAux a w 0,winNormAux a w 1] = winNormAux a w by
      funext i; fin_cases i <;> rfl]
    exact ht.exact ha hb hj hl

theorem winReturn_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) :
    (∃ d, WinReturn A J B L false d) ↔ ∃ m, WinTable A J B L m := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨m,_,ht⟩ := winReturn_bound ha.1 hb.1 hj hl h
    exact ⟨m,ht⟩
  · rintro ⟨m,h⟩
    exact ⟨m,winReturn_forget (winTable_realize ha hb hj hl h)⟩

theorem winReturn_minimum (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (h : ∃ d, WinReturn A J B L false d) :
    ∃ d m, IsLeast {i | WinReturn A J B L false i} d ∧
      IsLeast {i | WinReturn A J B L true i} m ∧
      IsLeast {i | WinTable A J B L i} m ∧ d ≤ m ∧ m ≤ d^2 := by
  classical
  have h' := (winReturn_iff ha hb hj hl).mp h
  have hp := winTable_realize ha hb hj hl (Nat.find_spec h')
  obtain ⟨m,hm,ht⟩ := winReturn_bound ha.1 hb.1 hj hl (Nat.find_spec h)
  refine ⟨Nat.find h,Nat.find h',⟨Nat.find_spec h,fun _ hx => Nat.find_min' h hx⟩,⟨hp,?_⟩,
    ⟨Nat.find_spec h',fun _ hx => Nat.find_min' h' hx⟩,Nat.find_min' h (winReturn_forget hp),
    (Nat.find_min' h' ht).trans hm⟩
  intro i hi
  obtain ⟨k,hk,ht⟩ := winReturn_pure_bound ha.1 hb.1 hj hl hi
  exact (Nat.find_min' h' ht).trans hk
end QuantumCommon
