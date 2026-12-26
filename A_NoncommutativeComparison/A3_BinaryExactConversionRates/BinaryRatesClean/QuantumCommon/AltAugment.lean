import QuantumCommon.AltSlack
import QuantumCommon.AltSepRat
import QuantumCommon.AltRows

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- Add a signed multiplier for every real scalar equality. -/
def altAugment (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (w : AltRow u.W v.W → ℚ) (C : Sq (u.W × v.W)) : ℝ :=
  f C + ∑ j, (w j : ℝ) * altRow u v j C

omit [DecidableEq I] [DecidableEq G] in
theorem altAugment_line (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x + b*f y)
    (w : AltRow u.W v.W → ℚ) (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altAugment u v f w (a • C + b • D) =
      a * altAugment u v f w C + b * altAugment u v f w D := by
  simp only [altAugment,hf C D a b hab,altRow_line u v _ C D a b hab,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  simp only [mul_left_comm (w _ : ℝ) a,mul_left_comm (w _ : ℝ) b]
  ring

theorem altAugment_on (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (w : AltRow u.W v.W → ℚ) {C : Sq (u.W × v.W)} (h : C ∈ altDomain u v) :
    altAugment u v f w C = f C := by
  simp [altAugment,((altDomain_slice u v C).mp h).2]

theorem altAugment_iff (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (hc : Continuous f)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x + b*f y) :
    (∀ C ∈ altDomain u v, f C < 0) ↔
    ∃ (w : AltRow u.W v.W → ℚ) (ε : ℚ), 0 < ε ∧
      (altSlack (altAugment u v f w) (Fintype.card u.W) ε).PosSemidef := by
  have hd : 0 < (Fintype.card u.W : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    obtain ⟨w,ε,hε,he⟩ := finite_affine_equality_rat
      (altSlice_compact (u.W × v.W) (Fintype.card u.W)) (altSlice_convex _ _)
      hc (fun x y a b _ _ h => hf x y a b h)
      (altRow_continuous u v) (fun j x y a b _ _ h => altRow_line u v j x y a b h)
      (by rintro ⟨C,hC,hh,hr⟩; exact (h C ((altDomain_slice u v C).mpr ⟨hC,hr⟩)).not_ge hh)
    exact ⟨w,ε,hε,(altSlack_iff _ (altAugment_line u v f hf w) hd _).mpr he⟩
  · rintro ⟨w,ε,hε,h⟩ C hC
    have he := (altSlack_iff _ (altAugment_line u v f hf w) hd _).mp h
      C ((altDomain_slice u v C).mp hC).1
    rw [altAugment_on u v f w hC] at he
    exact he.trans_lt (neg_neg_of_pos (by exact_mod_cast hε))

end QuantumCommon
