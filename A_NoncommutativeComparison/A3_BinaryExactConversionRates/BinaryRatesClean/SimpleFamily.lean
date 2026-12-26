import ActualMoments
import FormConclusion
import EvalLaw

noncomputable section
namespace PeakForms
open Matrix JointGrid SingleSign CongruentForms TraceStates
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 650000

variable {L : Type}

structure FamilySeed (P : Packet L) (S : Finset (Packet L)) (m : Packet L → ℕ) : Prop where
  ne : ∀ X ∈ S, Nonempty X.D
  simple : ∀ X ∈ S, Simple X
  embed : ∀ X ∈ S, ∃ U : Matrix P.D X.D ℂ, Uᴴ * U = 1 ∧ Links P X U
  disjoint : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → ∀ T, Links X Y T → T = 0
  pos : ∀ X ∈ S, 0 < m X

structure SimpleFamily (P : Packet L) (S : Finset (Packet L)) (m : Packet L → ℕ) : Prop
    extends FamilySeed P S m where
  value : ∀ {D : ℝ} {g : Packet L → ℝ}, EvalLaw D g → g P = ∑ X ∈ S, (m X : ℝ) * g X
  card : Fintype.card P.D = ∑ X ∈ S, m X * Fintype.card X.D

def FamilyStep (P X : Packet L) : Prop :=
  ∀ U : Matrix P.D X.D ℂ, Uᴴ * U = 1 → Links P X U →
    ∀ S m, FamilySeed P S m → ∃ S' m', FamilySeed P S' m' ∧
      (∑ Z ∈ S', m' Z * Fintype.card Z.D) =
        Fintype.card X.D + (∑ Z ∈ S, m Z * Fintype.card Z.D) ∧
      ∀ {D : ℝ} {g : Packet L → ℝ}, EvalLaw D g →
        (∑ Z ∈ S', (m' Z : ℝ) * g Z) = g X + (∑ Z ∈ S, (m Z : ℝ) * g Z)

theorem step_simple (P X : Packet L) (sx : Simple X) : FamilyStep P X := by
  classical
  intro U hu lu S m h
  rcases isEmpty_or_nonempty X.D with emptyX | neX
  · refine ⟨S,m,h,by simp,fun {_ _} r => ?_⟩
    rw [r.empty X,zero_add]
  by_cases found : ∃ Y ∈ S, ∃ T, Links X Y T ∧ T ≠ 0
  · obtain ⟨Y,hy,T,ht,nt⟩ := found
    obtain ⟨a,_,a1,a2⟩ := simple_link sx (h.simple Y hy) ht nt
    have card : Fintype.card Y.D = Fintype.card X.D := by
      have e := Matrix.trace_mul_comm (a • T)ᴴ (a • T)
      rw [a1,a2,Matrix.trace_one,Matrix.trace_one] at e
      exact_mod_cast e
    let m' := fun Z => (if Z = Y then 1 else 0) + m Z
    refine ⟨S,m',⟨h.ne,h.simple,h.embed,h.disjoint,fun Z hz =>
      add_pos_of_nonneg_of_pos (Nat.zero_le _) (h.pos Z hz)⟩,?_,fun {_ g} r => ?_⟩
    · simp [m',add_mul,ite_mul,Finset.sum_add_distrib,hy,card]
    · have e : g Y = g X := by
        refine r.unitary Y X (a • T) a1 a2 fun i => ?_
        rw [Matrix.smul_mul,Matrix.mul_smul,ht i]
      simp [m',add_mul,ite_mul,Finset.sum_add_distrib,hy,e]
  have zero (Y : Packet L) (hy : Y ∈ S) (T) (ht : Links X Y T) : T = 0 :=
    Classical.byContradiction fun nt => found ⟨Y,hy,T,ht,nt⟩
  have fresh : X ∉ S := by
    intro hx
    exact one_ne_zero (zero X hx 1 fun i => by rw [Matrix.one_mul,Matrix.mul_one])
  let m' := fun Z => if Z = X then 1 else m Z
  have old (Z : Packet L) (hz : Z ∈ S) : m' Z = m Z :=
    ite_eq_right fun (e : Z = X) => fresh (e ▸ hz)
  have seed : FamilySeed P (insert X S) m' := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro Y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact neX
      exact h.ne Y hy
    · intro Y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact sx
      exact h.simple Y hy
    · intro Y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨U,hu,lu⟩
      exact h.embed Y hy
    · intro Y hy Z hz e T ht
      rcases Finset.mem_insert.mp hy with hy|hy
      · subst Y
        exact zero Z ((Finset.mem_insert.mp hz).resolve_left e.symm) T ht
      rcases Finset.mem_insert.mp hz with hz|hz
      · subst Z
        simpa only [conjTranspose_conjTranspose,conjTranspose_zero] using
          congrArg Matrix.conjTranspose (zero Y hy _ ht.star)
      exact h.disjoint Y hy Z hz e T ht
    · intro Y hy
      rcases Finset.mem_insert.mp hy with hy|hy
      · simp [m',hy]
      rw [old Y hy]
      exact h.pos Y hy
  refine ⟨insert X S,m',seed,?_,fun {_ g} _ => ?_⟩
  · rw [Finset.sum_insert fresh,show m' X = 1 by simp [m'],one_mul]
    exact congrArg (Fintype.card X.D + ·) (Finset.sum_congr rfl fun Z hz => by rw [old Z hz])
  · rw [Finset.sum_insert fresh,show m' X = 1 by simp [m'],Nat.cast_one,one_mul]
    exact congrArg (g X + ·) (Finset.sum_congr rfl fun Z hz => by rw [old Z hz])

theorem step_parts (P X Y Z : Packet L) (p : Parts X Y Z)
    (hy : FamilyStep P Y) (hz : FamilyStep P Z) : FamilyStep P X := by
  intro U hu lu S m h
  obtain ⟨S₁,m₁,h₁,c₁,v₁⟩ := hz (U*p.w) (by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,p.iso'])
    (lu.comp p.second) S m h
  obtain ⟨S₂,m₂,h₂,c₂,v₂⟩ := hy (U*p.u) (by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,p.iso])
    (lu.comp p.first) S₁ m₁ h₁
  refine ⟨S₂,m₂,h₂,?_,fun {_ _} r => ?_⟩
  · rw [c₂,c₁,p.card,add_assoc]
  · rw [v₂ r,v₁ r,eval_parts p r,add_assoc]

theorem simple_family (P : Packet L) : ∃ S m, SimpleFamily P S m := by
  have e := packet_induction (FamilyStep P) (step_simple P) (step_parts P) P
  have seed : FamilySeed P ∅ (fun _ => 0) := by constructor <;> simp
  obtain ⟨S,m,h,card,val⟩ := e 1 (by simp) (fun i => by rw [Matrix.one_mul,Matrix.mul_one]) _ _ seed
  refine ⟨S,m,⟨h,fun {_ _} r => ?_,?_⟩⟩
  · simpa only [Finset.sum_empty,add_zero] using (val r).symm
  · simpa only [Finset.sum_empty,add_zero] using card.symm

end PeakForms
#print axioms PeakForms.FamilySeed
#print axioms PeakForms.SimpleFamily
#print axioms PeakForms.FamilyStep
#print axioms PeakForms.step_simple
#print axioms PeakForms.step_parts
#print axioms PeakForms.simple_family
