import SpliceCenter

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


structure Probe (X Y E : Matrix I I ℂ) (p q : ℝ) : Prop where
  pos : 0 ≤ E
  cap : E ≤ 1
  sep : q < p
  first : (X * E).trace = p
  second : (Y * E).trace = q

def increase (p q : ℝ) (B C : Matrix O O ℂ) :=
  C + (1-q) • ((p-q)⁻¹ • (B-C))

def decrease (p q : ℝ) (B C : Matrix O O ℂ) :=
  C - q • ((p-q)⁻¹ • (B-C))

omit [DecidableEq O] [Fintype O] in
theorem mix_adjust (p q t : ℝ) (B C : Matrix O O ℂ) :
    t • increase p q B C + (1-t) • decrease p q B C =
      C + (t-q) • ((p-q)⁻¹ • (B-C)) := by
  unfold increase decrease
  module

omit [DecidableEq O] [Fintype O] in
theorem real_cast (p : ℝ) (B : Matrix O O ℂ) : (p : ℂ) • B = p • B := by
  ext i j
  simp [Complex.real_smul]

omit [DecidableEq O] in
theorem adjust_row {G : Matrix I I ℂ} {p q t : ℝ}
    (z : X.trace = 1) (u : (X * E).trace = t) (B C V : Matrix O O ℂ) (d : ℝ) :
    (X*E).trace • (d • V + increase p q B C) +
        (X*(1-E)).trace • (d • V + decrease p q B C) +
        (X*(G-d • (1 : Matrix I I ℂ))).trace • V =
      (C + (t-q) • ((p-q)⁻¹ • (B-C))) + (X*G).trace • V := by
  rw [← mix_adjust,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,trace_sub,trace_sub,Matrix.trace_smul,z,u,Complex.real_smul,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,real_cast,real_cast,sub_smul (X*G).trace,real_cast,
    smul_add,smul_add]
  module

theorem adjust {G : Matrix I I ℂ} {p q d : ℝ}
    (pr : Probe X Y E p q) (tx : X.trace = 1) (ty : Y.trace = 1)
    (v : V.PosSemidef) (tv : V.trace = 1) (b : B.trace = 0) (c : C.trace = 0)
    (pg : d • (1 : Matrix I I ℂ) ≤ G)
    (pa : (d • V + increase p q B C).PosSemidef)
    (pb : (d • V + decrease p q B C).PosSemidef) :
    Piece X Y G (B + (X*G).trace • V) (C + (Y*G).trace • V) := by
  have s := ((Piece.prepare (X:=X) (Y:=Y) pr.pos.posSemidef pa).add
    (Piece.prepare (sub_nonneg.mpr pr.cap).posSemidef pb)).add
      (Piece.reset (sub_nonneg.mpr pg).posSemidef v tv)
  have l : (d • V + increase p q B C).trace = (d:ℂ) := by
    simp [increase,Matrix.trace_smul,tv,b,c,Complex.real_smul]
  have r : (d • V + decrease p q B C).trace = (d:ℂ) := by
    simp [decrease,Matrix.trace_smul,tv,b,c,Complex.real_smul]
  have k : (d:ℂ) • E + (d:ℂ) • (1-E) + (G - d • (1 : Matrix I I ℂ)) = G := by
    rw [real_cast,real_cast,smul_sub]
    abel
  rw [l,r,k,adjust_row tx pr.first,adjust_row ty pr.second,
    smul_inv_smul₀ (sub_pos.mpr pr.sep).ne',sub_self,zero_smul,add_zero,
    add_sub_cancel] at s
  exact s

end FlagSplice
