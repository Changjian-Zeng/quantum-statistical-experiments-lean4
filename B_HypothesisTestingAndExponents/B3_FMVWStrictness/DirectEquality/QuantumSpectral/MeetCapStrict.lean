import QuantumSpectral.MeetCapShape

noncomputable section
namespace QuantumSpectral
open Set Filter Topology Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


variable {a b r h : ℝ}

theorem short_between (r : ℝ) (k : a < b) :
    ∃ c ∈ Ioo a b, shortSlope r c =
      (Real.log (shortCap r b) - Real.log (shortCap r a)) / (b-a) :=
  exists_hasDerivAt_eq_slope (fun x => Real.log (shortCap r x)) (shortSlope r) k
    (fun x _ => (short_slope_deriv r x).continuousAt.continuousWithinAt)
    (fun x _ => short_slope_deriv r x)

theorem short_cap_lt_left (k : a < b) (n : 0 ≤ shortSlope r b) :
    shortCap r a < shortCap r b := by
  obtain ⟨c,hi,e⟩ := short_between r k
  have u := n.trans_lt (short_slope_strict r hi.2)
  rw [e,lt_div_iff₀ (sub_pos.mpr k),zero_mul,sub_pos] at u
  exact (Real.log_lt_log_iff (short_cap_pos _ _) (short_cap_pos _ _)).mp u

theorem short_cap_lt_right (k : a < b) (n : shortSlope r a ≤ 0) :
    shortCap r b < shortCap r a := by
  obtain ⟨c,hi,e⟩ := short_between r k
  have u := (short_slope_strict r hi.1).trans_le n
  rw [e,div_lt_iff₀ (sub_pos.mpr k),zero_mul,sub_neg] at u
  exact (Real.log_lt_log_iff (short_cap_pos _ _) (short_cap_pos _ _)).mp u

theorem short_unique_max (z : shortSlope r h = 0) (x : ℝ) (k : x ≠ h) :
    shortCap r x < shortCap r h := by
  rcases k.lt_or_gt with e|e
  · exact short_cap_lt_left e z.ge
  · exact short_cap_lt_right e z.le

theorem short_critical (hr : r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2)) :
    ∃ h ∈ Ioo (0:ℝ) 1, shortSlope r h = 0 ∧
      ∀ x : ℝ, x ≠ h → shortCap r x < shortCap r h := by
  have c : Continuous (shortSlope r) := by
    unfold shortSlope
    simp only [Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  have a : shortSlope r 1 < 0 := by rw [short_slope_one]; linarith [hr.2]
  have b : 0 < shortSlope r 0 := by rw [short_slope_zero]; linarith [hr.1]
  obtain ⟨h,hi,z⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
    (show (0:ℝ) ∈ Icc (shortSlope r 1) (shortSlope r 0) from ⟨a.le,b.le⟩)
  have p := hi.1.lt_of_ne (fun e => b.ne (z.symm.trans (congrArg (shortSlope r) e.symm)))
  have q := hi.2.lt_of_ne (fun e => a.ne ((congrArg (shortSlope r) e.symm).trans z))
  exact ⟨h,⟨p,q⟩,z,short_unique_max z⟩

theorem short_cap_strict_iff (r : ℝ) :
    (∃ h ∈ Ioo (0:ℝ) 1, max (shortCap r 0) (shortCap r 1) < shortCap r h) ↔
      r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) := by
  constructor
  · rintro ⟨h,hi,z⟩
    obtain ⟨m,n⟩ := max_lt_iff.mp z
    constructor
    · by_contra! l
      exact m.asymm (short_cap_lt_right hi.1 (by rw [short_slope_zero]; linarith))
    · by_contra! l
      exact n.asymm (short_cap_lt_left hi.2 (by rw [short_slope_one]; linarith))
  · intro hr
    obtain ⟨h,hi,_,top⟩ := short_critical hr
    exact ⟨h,hi,max_lt (top 0 hi.1.ne) (top 1 hi.2.ne')⟩

end QuantumSpectral

#print axioms QuantumSpectral.short_between
#print axioms QuantumSpectral.short_cap_lt_left
#print axioms QuantumSpectral.short_cap_lt_right
#print axioms QuantumSpectral.short_unique_max
#print axioms QuantumSpectral.short_critical
#print axioms QuantumSpectral.short_cap_strict_iff
