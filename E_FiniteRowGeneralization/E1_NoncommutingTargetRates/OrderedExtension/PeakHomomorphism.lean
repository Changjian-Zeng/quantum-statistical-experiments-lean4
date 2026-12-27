import PeakRelative
import LiftParts

noncomputable section
namespace PacketSystems.PeakExtension
open PacketSystems.Lift
variable {T : Type}

namespace Scale

variable (p : Scale T)
theorem same_mass {A B : System T} (e : totalMass A = totalMass B) :
    p.reading A - p.reading B = p.v A - p.v B := by
  rw [p.relative,p.normalized A B e,p.normalized B A e.symm]

theorem reading_mono {A B : System T} (h : reaches A B) : p.reading A ≤ p.reading B := by
  have e : totalMass A = totalMass B := by
    exact reaches_total h
  rw [← sub_nonpos,p.same_mass e,sub_nonpos]
  exact p.mono h

theorem reading_law (A : States T) : p.reading (PacketSystems.mass A) = p.v (PacketSystems.mass A) := by
  have e := p.same_mass ((total_lift A).trans (total_one T).symm)
  have b := p.mul 1 1
  rw [one_mul] at b
  rw [p.reading_one] at e
  linarith

end Scale


variable [Fintype T] {X : States T} {f : States T → ℝ}

theorem peak_large (hf : Stable X f) (hp : PeakRule f) (A B : System T) :
    ∃ n : ℕ, score f (A+B) <
      score f (A*(mass X)^n+B) := by
  let U := mass X
  have h := hf
  have hu : score f U = 1 := (score_record h _).trans hf.unit
  obtain ⟨L,R,p,pp,hl,hr⟩ := split_parts A B
  obtain ⟨n,hn⟩ := exists_nat_gt (score f (A+B) + score f (L+R))
  have e (n : ℕ) : totalMass (U^n) = 1 := by
    induction n with
    | zero => rw [pow_zero,total_one]
    | succ n ih => rw [pow_succ,total_prod,ih,one_mul,total_lift]
  have h1 : totalMass (A*L*U^n) = fun _ => p := by rw [total_prod,e,mul_one,hl]
  have h2 : totalMass (A*R*U^n+B*(L+R)) = fun _ => 1-p := by
    rw [total_sum,total_prod,e,mul_one,← total_sum,hr]
  have hs := sum_record pp h1 h2
  rw [show A*L*U^n + (A*R*U^n+B*(L+R)) = (A*U^n+B)*(L+R) by
    simp only [add_mul,mul_add]; ac_rfl] at hs
  have k : score f (A*U^n+B) + score f (L+R) =
      max (score f (A*R*U^n+B*(L+R))) (score f (A*L*U^n)) := by
    rw [← score_prod h,hs,score_record h]
    exact hp p pp _ _
  have u := le_max_right (score f (A*R*U^n+B*(L+R))) (score f (A*L*U^n))
  rw [← k,score_prod h,score_power h,hu,mul_one] at u
  have v : 0 ≤ score f (A*L) := h.pos _
  refine ⟨n,?_⟩
  change score f (A+B) < score f (A*U^n+B)
  linarith


def selected (hf : Stable X f) (hp : PeakRule f) : Scale T where
  U := mass X
  v := score f
  norm := total_lift _
  unit := by rw [score_record hf]; exact hf.unit
  mul := score_prod hf
  join := peak_sum hf hp
  mono := score_mono hf
  large := peak_large hf hp

theorem full_peak (hf : Stable X f) (hp : PeakRule f) :
    ∃ F : System T → ℝ, (∀ A B, F (A+B) = max (F A) (F B)) ∧
      (∀ A B, F (A*B) = F A + F B) ∧ (∀ A B, reaches A B → F A ≤ F B) ∧
      ∀ Y : States T, F (mass Y) = f Y := by
  let p := selected hf hp
  exact ⟨p.reading,p.reading_add,p.reading_mul,fun _ _ h => p.reading_mono h,
    fun Y => (p.reading_law Y).trans (score_record hf Y)⟩

end PacketSystems.PeakExtension
