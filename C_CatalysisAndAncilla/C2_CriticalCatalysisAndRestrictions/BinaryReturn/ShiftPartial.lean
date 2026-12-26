import ShiftBalance

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q γ c : ℝ} {A B : Jet J O} {D : Jet J I}
  {z : J → ℝ} {m : J → ℕ} {u : ℝ → ℝ} {N : ℕ}

def raw (X Y : Matrix I I ℂ) (D : Jet J I) (A B : Jet J O) :=
  ∀ i, Piece X Y (D.up i) (A.up i) (B.up i) ∧ Piece X Y (D.down i) (A.down i) (B.down i)

def defect (A : Jet J O) (U V : Matrix O O ℂ) (z : J → ℝ) (s : ℝ) :=
  center V U - center V (A.output z s)

theorem modify_partial (pr : Probe X Y E p q)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef) (tv : V.trace = 1)
    (e : (N:ℝ)*h = c) (hc : 0 < c) (g : 0 < γ) (l : γ ≤ r)
    (w : raw X Y D A B)
    (cap : (r+r+r+d+r+r) • (1 : Matrix I I ℂ) ≤ 1 - D.total)
    (k : between p q r (A.flow (realShift m h) (u t) c γ) (B.flow (realShift m h) (u t-1) c γ))
    (x : Boundary A V (realShift m h) (u t) t)
    (y : Boundary B V (realShift m h) (u t-1) t)
    (z : Correctable p q d V (defect A U V (realShift m h) (u t))
      (defect B V V (realShift m h) (u t-1))) :
    Partial X Y U V (modify D A B V E p q u m N h c γ) u h r d p q t := by
  let a := A.flow (realShift m h) (u t) c γ
  let b := B.flow (realShift m h) (u t-1) c γ
  have f := response_pos pr k
  obtain ⟨i,j⟩ := response_trace pr tx ty a b
  let H := response E p q a b
  refine ⟨?_,?_,x.balance e hc tv γ,Boundary.balance (u:=fun t => u t-1) y e hc tv γ,?_⟩
  · rintro (_|i)
    · have a₀ := Piece.reset (X:=X) (Y:=Y) f.1.posSemidef hv tv
      change Piece X Y H ((X*H).trace • V) ((Y*H).trace • V) at a₀
      change (X*H).trace = a at i
      change (Y*H).trace = b at j
      rw [i,j,real_cast,real_cast] at a₀
      have b₀ := Piece.reset (X:=X) (Y:=Y)
        (smul_nonneg g.le (zero_le_one : (0:Matrix I I ℂ) ≤ 1)).posSemidef hv tv
      rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,
        trace_smul,trace_smul,tx,ty,Complex.real_smul,mul_one,real_cast] at b₀
      exact ⟨a₀,b₀⟩
    exact w i
  · change (r+r+r+d) • (1 : Matrix I I ℂ) ≤ 1 -
      ∑ i : Option J, (i.elim H D.up + i.elim (γ • (1:Matrix I I ℂ)) D.down)
    rw [Fintype.sum_option]
    simp only [Option.elim_none,Option.elim_some]
    have a₀ : H + γ • (1 : Matrix I I ℂ) ≤ (r+r) • (1 : Matrix I I ℂ) := by
      rw [add_smul]
      exact add_le_add f.2 (smul_le_smul_of_nonneg_right l zero_le_one)
    rw [le_sub_iff_add_le,← add_assoc]
    rw [show r+r+r+d+r+r = r+r+r+d+(r+r) by ring,add_smul,le_sub_iff_add_le] at cap
    exact (add_le_add (add_le_add le_rfl a₀) le_rfl).trans cap
  unfold defect at z
  rw [← A.center V m u N tv γ t h c,← B.center V m (fun t => u t-1) N tv γ t h c] at z
  exact z

end SlopeSufficiency
