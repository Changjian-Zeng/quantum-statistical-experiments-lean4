import PeakLetters

noncomputable section
namespace PacketSystems.PeakExtension
open JointGrid CongruentForms QuantumCommon PacketSystems.Lift OrderFamily PositiveCharacters Real
open scoped Classical
set_option maxHeartbeats 1000000
variable {T : Type} {F : System T → ℝ}

variable [Fintype T] [Nonempty T] {X : States T} {f : States T → ℝ}

theorem peak_representation (hf : Stable X f) (hp : PeakRule f) :
    ∃ (b : T) (c : T → ℝ) (g : Packet T → ℝ) (u : ℝ),
      0 < u ∧ c b = 1 ∧ (∑ i, c i) = 0 ∧ (∀ i, i ≠ b → c i ≤ 0) ∧
      OrderFamily.Peak c g ∧ ∀ Z : States T, log (g Z.val.val) = f Z / u := by
  obtain ⟨F,hs,hm,ho,he⟩ := full_peak hf hp
  have hu : F 1 = 0 := by
    have h := hm 1 1
    rw [mul_one] at h
    linarith
  let E := fun A => exp (F A)
  have eu : E 1 = 1 := by simp [E,hu]
  have ep : ∀ A, 0 < E A := fun _ => exp_pos _
  have em : ∀ A B, E (A*B) = E A * E B := by
    intro A B
    simp only [E,hm,exp_add]
  have es : ∀ A B, E (A+B) = max (E A) (E B) := by
    intro A B
    exact (congrArg exp (hs A B)).trans (exp_monotone.map_max)
  have eo : ∀ A B, reaches A B → E A ≤ E B := fun A B h => exp_le_exp.mpr (ho A B h)
  obtain ⟨w,uniq,ws,q⟩ := tropical_form (scalar_character ep eu em)
    (scalar_peak es eu em) (scalar_maximum es eo)
  obtain ⟨b,hb⟩ := nontrivial_weights hf hs he ws q
  let G := fun A => exp (F A / w b)
  have gp : ∀ A, 0 < G A := fun _ => exp_pos _
  have gm : ∀ A B, G (A*B) = G A * G B := by
    intro A B
    simp only [G,hm,add_div,exp_add]
  have gm' : Monotone (fun t : ℝ => exp (t / w b)) :=
    fun _ _ h => exp_le_exp.mpr (div_le_div_of_nonneg_right h hb.le)
  have gs : ∀ A B, G (A+B) = max (G A) (G B) := fun A B =>
    (congrArg (fun t => exp (t / w b)) (hs A B)).trans (gm'.map_max)
  have go : ∀ A B, reaches A B → G A ≤ G B := fun A B h => gm' (ho A B h)
  refine ⟨b,fun i => w i / w b,packetRead G,w b,hb,div_self hb.ne',?_,?_,
    ⟨⟨packet_nonneg gp,packet_pos gp,packet_mul gm,?_⟩,packet_join gs gp,packet_backward go⟩,?_⟩
  · rw [← Finset.sum_div,ws,zero_div]
  · intro i ne
    exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp fun h => ne (uniq i b h hb)) hb.le
  · intro x
    have hx : Strict (fun i => exp (x i)) := fun _ => exp_pos _
    have z := (q _ hx).2
    rw [scalar_value E hx] at z
    simp only [E,log_exp] at z
    rw [packet_value G _ (show Nonempty Unit from inferInstance)]
    apply congrArg exp
    change F (state (ray _ hx)) / w b = _
    rw [z,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,mul_div_assoc]
  · intro Z
    rw [packet_mass]
    simp only [G,log_exp,he]

end PacketSystems.PeakExtension
