import LogPair

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Real

variable {R T : Packet L → ℝ}

theorem combine_bounds {a b c d z : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : max (b*c) (a*d) ≤ z*(a*c)) : b ≤ z*a ∧ d ≤ z*c := by
  obtain ⟨x,y⟩ := max_le_iff.mp h
  rw [← mul_assoc] at x
  rw [mul_left_comm] at y
  exact ⟨(mul_le_mul_iff_left₀ hc).mp x,(mul_le_mul_iff_right₀ ha).mp y⟩

theorem finite_pair {J : Type*} (r : TopLaw R) (W : J → Packet L)
    (nw : ∀ j, Nonempty (W j).D) (s : Finset J) :
    ∃ U V : Packet L, Nonempty U.D ∧ Nonempty V.D ∧ R U = R V ∧
      ∀ T : Packet L → ℝ, TopLaw T → ∀ δ : ℝ, T V ≤ exp δ * T U →
        ∀ j ∈ s, |log (R (W j)) - log (T (W j))| ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Packet.one L,Packet.one L,⟨()⟩,⟨()⟩,rfl,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨A,B,na,nb,ab,u⟩ := pair_single r (W j) (nw j)
    obtain ⟨C,D,nc,nd,cd,w⟩ := ih
    have hbc := inhabited_prod (X:=B) (Y:=C) nb nc
    have had := inhabited_prod (X:=A) (Y:=D) na nd
    refine ⟨A.prod C,(B.prod C).sum (A.prod D),inhabited_prod na nc,
      inhabited_sum hbc _,?_,?_⟩
    · rw [r.add _ _ hbc had,r.mul A C na nc,r.mul B C nb nc,r.mul A D na nd,ab,cd,max_self]
    intro T t δ h i hi
    rw [t.add _ _ hbc had,t.mul A C na nc,t.mul B C nb nc,t.mul A D na nd] at h
    obtain ⟨x,y⟩ := combine_bounds (t.pos A na) (t.pos C nc) h
    rcases Finset.mem_insert.mp hi with e|m
    · subst i
      exact u T t δ x
    · exact w T t δ y i m

theorem uniform_logs {J : Type*} {I : Type*} [Fintype J] {F : I → Packet L → ℝ}
    (r : TopLaw R) (t : ∀ i, TopLaw (F i))
    (h : ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ a : ℝ, 1 < a →
      ∃ i, R X * F i Y ≤ a * (R Y * F i X))
    (W : J → Packet L) (nw : ∀ j, Nonempty (W j).D) {δ : ℝ} (d : 0 < δ) :
    ∃ i, ∀ j, |log (R (W j)) - log (F i (W j))| ≤ δ := by
  obtain ⟨U,V,u,v,e,b⟩ := finite_pair r W nw Finset.univ
  obtain ⟨i,c⟩ := h U V u v (exp δ) (one_lt_exp_iff.mpr d)
  rw [← e, mul_left_comm (exp δ)] at c
  exact ⟨i,fun j => b _ (t i) δ ((mul_le_mul_iff_right₀ (r.pos U u)).mp c) j (Finset.mem_univ j)⟩

end ExteriorPowers
#print axioms ExteriorPowers.combine_bounds
#print axioms ExteriorPowers.finite_pair
#print axioms ExteriorPowers.uniform_logs
