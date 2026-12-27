import CharacterRestriction

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {F : System T → ℝ}


theorem uniform_character (hp : ∀ A, 0 < F A) (hu : F 1 = 1)
    (ha : ∀ A B, F (A+B) = F A + F B) :
    ∀ p (h : 0 < p), F (state (weight T p h)) = p := by
  let g (x : ℝ) := if h : 0 < x then F (state (weight T x h)) else 0
  have add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : g (x+y) = g x + g y := by
    rcases hx.eq_or_lt with e|hx
    · rw [← e,zero_add]
      simp [g]
    rcases hy.eq_or_lt with e|hy
    · rw [← e,add_zero]
      simp [g]
    simp only [g,dite_eq_left hx,dite_eq_left hy,dite_eq_left (add_pos hx hy)]
    rw [scalar_sum T hx hy,ha]
  have inc {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : g x ≤ g y := by
    rw [← sub_add_cancel y x,add (sub_nonneg.mpr hy) hx]
    apply le_add_of_nonneg_left
    unfold g
    split
    · exact (hp _).le
    exact le_rfl
  have nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : g (n*x) = n*g x := by
    induction n with
    | zero => simp [g]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,add (by positivity) hx,ih,add_mul,one_mul]
  have one : g 1 = 1 := by simp [g,weight_one,hu]
  intro p h
  have eq : g p = 1*p := by
    refine slope_eq h.le zero_le_one ?_ ?_
    · intro m n le
      have e := inc (x := (m:ℝ)*p) (by positivity)
        (show (m:ℝ)*p ≤ n*1 by simpa using le)
      rwa [nat h.le,nat zero_le_one,one] at e
    intro m n le
    have e := inc (x := (n:ℝ)*1) (by positivity)
      (show (n:ℝ)*1 ≤ m*p by simpa using le)
    rwa [nat h.le,nat zero_le_one,one] at e
  simpa only [g,dite_eq_left h,one_mul] using eq

variable [Fintype T] [Nonempty T]

theorem lower_packet (hp : ∀ A, 0 < F A) (hu : F 1 = 1)
    (ha : ∀ A B, F (A+B) = F A + F B) (hm : ∀ A B, F (A*B) = F A * F B)
    (h : ∀ A B, reaches A B → F B ≤ F A) :
    ∃ w : T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ OrderFamily.Lower w (packetRead F) := by
  obtain ⟨w,u,s,q⟩ := PositiveCharacters.super_form (scalar_character hp hu hm)
    (scalar_degree hm (uniform_character hp hu ha)) (scalar_super ha h)
  exact ⟨w,u,s,scalar_packet hp hm q,packet_add ha,packet_forward h⟩

theorem ordinary_packet (hp : ∀ A, 0 < F A) (hu : F 1 = 1)
    (ha : ∀ A B, F (A+B) = F A + F B) (hm : ∀ A B, F (A*B) = F A * F B)
    (h : ∀ A B, reaches A B → F B ≤ F A) :
    ∃ w : T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ CongruentForms.Ordinary w (packetRead F) := by
  obtain ⟨w,u,s,r⟩ := lower_packet hp hu ha hm h
  exact ⟨w,u,s,r.ordinary u s⟩

end PacketSystems.Lift
