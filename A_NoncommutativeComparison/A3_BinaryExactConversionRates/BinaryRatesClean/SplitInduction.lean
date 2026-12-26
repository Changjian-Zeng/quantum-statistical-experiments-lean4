import SplitData
import SpectralSlice
import ProjectionFrame

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {L : Type}

theorem packet_split {X : Packet L} (h : ¬ Simple X) :
    ∃ Y Z : Packet L, Nonempty Y.D ∧ Nonempty Z.D ∧ Nonempty (Parts X Y Z) := by
  obtain ⟨P,hh,hi,nz,no,comm⟩ := spectral_slice h
  obtain ⟨Y,U,ui,ur,ul⟩ := projection_frame hh hi comm
  have hq : (1-P).IsHermitian := Matrix.isHermitian_one.sub hh
  have iq : (1-P) * (1-P) = 1-P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have cq : Links X X (1-P) := by
    intro i
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, comm i]
  obtain ⟨Z,V,vi,vr,vl⟩ := projection_frame hq iq cq
  have u : Nonempty Y.D := by
    by_contra! he
    apply nz
    rw [← ur]
    ext i j : 1
    simp [Matrix.mul_apply]
  have v : Nonempty Z.D := by
    by_contra! he
    apply no
    have e : 1-P = 0 := by
      rw [← vr]
      ext i j : 1
      simp [Matrix.mul_apply]
    exact (sub_eq_zero.mp e).symm
  exact ⟨Y,Z,u,v,⟨⟨U,V,ui,vi,by rw [ur,vr,add_sub_cancel],ul,vl⟩⟩⟩

theorem packet_induction (P : Packet L → Prop) (base : ∀ X, Simple X → P X)
    (step : ∀ X Y Z, Parts X Y Z → P Y → P Z → P X) (X : Packet L) : P X := by
  suffices h : ∀ (n : ℕ) (A : Packet L), Fintype.card A.D = n → P A from h _ X rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A e
    by_cases s : Simple A
    · exact base A s
    obtain ⟨Y,Z,ny,nz,⟨p⟩⟩ := packet_split s
    have a : 0 < Fintype.card Y.D := Fintype.card_pos
    have b : 0 < Fintype.card Z.D := Fintype.card_pos
    have k := p.card
    exact step A Y Z p (ih (Fintype.card Y.D) (by omega) Y rfl)
      (ih (Fintype.card Z.D) (by omega) Z rfl)

end TraceStates

#print axioms TraceStates.packet_split
#print axioms TraceStates.packet_induction
