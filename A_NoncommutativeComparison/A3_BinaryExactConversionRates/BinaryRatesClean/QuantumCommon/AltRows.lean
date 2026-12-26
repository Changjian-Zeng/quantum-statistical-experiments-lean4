import QuantumCommon.AltSlice

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


abbrev AltRow (I G : Type) := ((I × I) ⊕ (G × G)) × Bool

def altError (u : WinFace X) (v : WinFace Y)
    (r : (u.W × u.W) ⊕ (v.W × v.W)) (C : Sq (u.W × v.W)) : ℂ :=
  match r with
  | .inl (a,b) => (∑ j : v.W, C (a,j) (b,j)) - if a = b then 1 else 0
  | .inr (i,j) => linearOfChoi C u.core i j - v.core i j

def altRow (u : WinFace X) (v : WinFace Y)
    (r : AltRow u.W v.W) (C : Sq (u.W × v.W)) : ℝ :=
  if r.2 then (altError u v r.1 C).re else (altError u v r.1 C).im

omit [DecidableEq I] [DecidableEq G] in
theorem altRow_continuous (u : WinFace X) (v : WinFace Y) (r : AltRow u.W v.W) :
    Continuous (altRow u v r) := by
  have h : Continuous (altError u v r.1) := by
    rcases r.1 with ⟨i,j⟩|⟨i,j⟩
    · change Continuous (fun C : Sq (u.W × v.W) => (∑ k, C (i,k) (j,k)) - if i=j then 1 else 0)
      fun_prop
    · change Continuous (fun C : Sq (u.W × v.W) =>
        (∑ a, ∑ b, u.core a b * C (a,i) (b,j)) - v.core i j)
      fun_prop
  unfold altRow
  split
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

omit [DecidableEq I] [DecidableEq G] in
theorem altError_line (u : WinFace X) (v : WinFace Y)
    (r : (u.W × u.W) ⊕ (v.W × v.W)) (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altError u v r (a • C + b • D) = a • altError u v r C + b • altError u v r D := by
  have e (x y z : ℂ) : a • x + b • y - z = a • (x-z) + b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rcases r with ⟨i,j⟩|⟨i,j⟩
  · simp only [altError,Matrix.add_apply,Matrix.smul_apply,Finset.sum_add_distrib,
      ← Finset.smul_sum,e]
  · simp only [altError,altChoi_mix,Matrix.add_apply,Matrix.smul_apply,e]

omit [DecidableEq I] [DecidableEq G] in
theorem altRow_line (u : WinFace X) (v : WinFace Y)
    (r : AltRow u.W v.W) (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altRow u v r (a • C + b • D) = a * altRow u v r C + b * altRow u v r D := by
  simp only [altRow,altError_line _ _ _ _ _ a b hab,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  split <;> rfl

theorem altDomain_slice (u : WinFace X) (v : WinFace Y) (C : Sq (u.W × v.W)) :
    C ∈ altDomain u v ↔ C ∈ altSlice _ (Fintype.card u.W : ℝ) ∧ ∀ r, altRow u v r C = 0 := by
  constructor
  · rintro ⟨hp,ht,ha,_⟩
    refine ⟨⟨hp,?_⟩,?_⟩
    · simp [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,ht]
    · rintro ⟨⟨i,j⟩|⟨i,j⟩,b⟩ <;> simp [altRow,altError,ha,ht]
  · rintro ⟨⟨hp,_⟩,h⟩
    have he (r : (u.W × u.W) ⊕ (v.W × v.W)) : altError u v r C = 0 :=
      Complex.ext (by simpa [altRow] using h (r,true)) (by simpa [altRow] using h (r,false))
    refine ⟨hp,fun a b => sub_eq_zero.mp (he (.inl (a,b))),?_,by simp⟩
    ext i j : 1
    exact sub_eq_zero.mp (he (.inr (i,j)))

end QuantumCommon
