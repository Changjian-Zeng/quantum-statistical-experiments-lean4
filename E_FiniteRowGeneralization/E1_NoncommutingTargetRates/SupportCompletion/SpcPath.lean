import SpcSplit
import SpcModes

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open scoped Classical
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {m : ℕ}

scoped notation "HitCount" => (fun {D : Type} [Fintype D] {m : ℕ} (R : Sq D) (A : Fin m → Sq D) =>
  ∑ j, ite (A j * R = 0) (1:ℕ) 0)

def validWord (P : T → Sq D) (c : T → ℕ) (A : Fin m → Sq D) : Prop :=
  ∃ b : Fin m → ℕ, ∀ i, c i ≤ HitCount (P i) A ∨
    (∑ j, b j) < (∑ t, c t) ∧ ∀ j, b j = 0 → P i * A j = A j

def decAt (c : T → ℕ) (a : Unit ⊕ T) (i : T) :=
  if a = .inr i then c i - 1 else c i

theorem dec_total (c : T → ℕ) (t : T) (h : 0 < c t) :
    (∑ j, decAt c (.inr t) j) + 1 = ∑ i, c i := by
  have he : (∑ j : T, if t = j then 1 else 0 : ℕ) = 1 := by simp
  rw [← he,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : t = j
  · subst j
    simp [decAt]; omega
  simp [decAt,ht]

omit [DecidableEq D] in
theorem valid_cons (P : T → Sq D) (c : T → ℕ) (a : Unit ⊕ T)
    (R : Sq D) (A : Fin m → Sq D)
    (hA : validWord P (decAt c a) A)
    (hR : a = .inl () → ∀ i, 0 < c i → P i * R = R)
    (hz : ∀ i, a = .inr i → R * P i = 0) (hh : ∀ i, a = .inr i → c i = 0 → R = 0) :
    validWord P c (Fin.cons R A) := by
  obtain ⟨b,hb⟩ := hA
  have aux (i : T) :
      HitCount (P i) (Fin.cons R A) = (if R * P i = 0 then 1 else 0) + HitCount (P i) A := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  cases a with
  | inl a =>
    refine ⟨Fin.cons 0 b,fun i => ?_⟩
    simp only [aux,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add]
    rcases hb i with h|⟨h,h'⟩
    · left
      simp only [decAt,reduceCtorEq,ite_false] at h
      omega
    by_cases hc : 0 < c i
    · right
      refine ⟨by simpa [decAt] using h,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => simpa using fun _ : (0:ℕ) = 0 => hR rfl i hc
      | succ j => simpa using h' j
    left
    omega
  | inr t =>
    let u := if 0 < c t then 1 else 0
    have he : (∑ j, decAt c (.inr t) j) + u = ∑ j, c j := by
      by_cases ht : 0 < c t
      · simpa [u,ht] using dec_total c t ht
      have he : decAt c (.inr t) = c := by
        funext i
        by_cases hi : t = i
        · subst i
          simp [decAt,show c t = 0 by omega]
        simp [decAt,hi]
      simp [he,u,ht]
    refine ⟨Fin.cons u b,fun i => ?_⟩
    simp only [aux,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rcases hb i with h|⟨h,h'⟩
    · left
      by_cases hi : t = i
      · subst i
        rw [ite_eq_left (hz _ rfl)]
        simp only [decAt,ite_true] at h
        omega
      simp only [decAt,Sum.inr.injEq,hi,ite_false] at h
      omega
    right
    refine ⟨by omega,?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      intro hu
      have ht : c t = 0 := by unfold u at hu; split at hu <;> omega
      rw [hh _ rfl ht,Matrix.mul_zero]
    | succ j => simpa using h' j

end SupportCompletion
