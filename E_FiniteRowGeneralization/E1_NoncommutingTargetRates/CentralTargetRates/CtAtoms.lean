import SymmetricCondition
import DirectionalCalibration

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open SymmetricCondition

def Central (Y : T → Sq J) : Prop :=
  ∀ i j, Ortho (LinearMap.range (Y i).mulVecLin) * Y j =
    Y j * Ortho (LinearMap.range (Y i).mulVecLin)

omit [DecidableEq J] in
theorem fixes_range {P M : Sq J} (hi : P * P = P)
    (hr : LinearMap.range P.mulVecLin = LinearMap.range M.mulVecLin) : P * M = M :=
  projection_mul_of_le hi hr.ge

omit [DecidableEq J] in
theorem commute_projection {P M : Sq J} (hp : Pᴴ = P) (h : P*M = M*P) :
    P * Ortho (LinearMap.range M.mulVecLin) = Ortho (LinearMap.range M.mulVecLin) * P := by
  let E := Ortho (LinearMap.range M.mulVecLin)
  obtain ⟨hs,hi,hr⟩ := ortho_spec (LinearMap.range M.mulVecLin)
  have hc : E * (P * E) = P * E := by
    refine projection_mul_of_le hi ?_
    rw [hr]
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hr.le (LinearMap.mem_range_self E.mulVecLin x)
    change M *ᵥ y = E *ᵥ x at hy
    exact ⟨P *ᵥ y,by rw [mulVecLin_apply,mulVecLin_apply,← mulVec_mulVec,← hy,
      mulVec_mulVec,mulVec_mulVec,h]⟩
  have hd := congrArg Matrix.conjTranspose hc
  change Eᴴ = E at hs
  rw [conjTranspose_mul,conjTranspose_mul,hs,hp,Matrix.mul_assoc,hc] at hd
  exact hd

theorem atoms_finite (Y : T → Sq J) (hc : Central Y) (s : Finset T) :
    let P := fun i => Ortho (LinearMap.range (Y i).mulVecLin)
    ∃ (D : Type) (_f : Fintype D) (B : D → Sq J),
      (∑ a, B a) = 1 ∧ (∀ a, (B a)ᴴ = B a) ∧ (∀ a, B a * B a = B a) ∧
      (∀ a b, a ≠ b → B a * B b = 0) ∧ (∀ a i, B a * Y i = Y i * B a) ∧
      ∀ i ∈ s, ∀ a, P i * B a = B a ∨ P i * B a = 0 := by
  classical
  intro P
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,fun _ => 1,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨D,f,B,hb,hs,hi,ho,hy,he⟩ := ih
    let R : Bool → Sq J := fun b => if b then P t else 1-P t
    have hP : (P t)ᴴ = P t := (ortho_spec _).1
    have hPP : P t * P t = P t := (ortho_spec _).2.1
    have hR (b : Bool) : (R b)ᴴ = R b := by cases b <;> simp [R,hP]
    have hI (b : Bool) : R b * R b = R b := by
      cases b <;> simp [R,Matrix.mul_sub,Matrix.sub_mul,hPP]
    have hO (b c : Bool) (hne : b ≠ c) : R b * R c = 0 := by
      cases b <;> cases c <;> simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,
        R,ite_true,ite_false,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,sub_self]
    have hY (b : Bool) (i : T) : R b * Y i = Y i * R b := by
      have h : P t * Y i = Y i * P t := hc t i
      cases b <;> simp [R,Matrix.mul_sub,Matrix.sub_mul,h]
    have hC (a : D) (b : Bool) : B a * R b = R b * B a := by
      have h : B a * P t = P t * B a := commute_projection (hs a) (hy a t)
      cases b <;> simp [R,Matrix.mul_sub,Matrix.sub_mul,h]
    refine ⟨D × Bool,inferInstance,fun a => B a.1 * R a.2,?_,?_,?_,?_,?_,?_⟩
    · rw [Fintype.sum_prod_type]
      simpa [Fintype.sum_bool,R,Matrix.mul_sub] using hb
    · rintro ⟨a,b⟩
      exact (conjTranspose_mul _ _).trans (by rw [hs,hR,← hC])
    · rintro ⟨a,b⟩
      change B a * R b * (B a * R b) = B a * R b
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (R b),← hC,Matrix.mul_assoc,hI,
        ← Matrix.mul_assoc,hi]
    · rintro ⟨a,b⟩ ⟨x,y⟩ hne
      change B a * R b * (B x * R y) = 0
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (R b),← hC,Matrix.mul_assoc,← Matrix.mul_assoc]
      by_cases h : a = x
      · rw [hO b y (by intro e; exact hne (by rw [h,e])),Matrix.mul_zero]
      · rw [ho a x h,Matrix.zero_mul]
    · rintro ⟨a,b⟩ i
      change B a * R b * Y i = Y i * (B a * R b)
      rw [Matrix.mul_assoc,hY,← Matrix.mul_assoc,hy,Matrix.mul_assoc]
    · rintro i h ⟨a,b⟩
      change P i * (B a * R b) = B a * R b ∨ P i * (B a * R b) = 0
      rcases mem_insert.mp h with rfl|h
      · rw [hC,← Matrix.mul_assoc]
        cases b <;> simp [R,Matrix.mul_sub,hPP]
      · rw [← Matrix.mul_assoc]
        rcases he i h a with h'|h' <;> simp [h']

end CentralTargetRates
