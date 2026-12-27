import AnchorCoherenceObstruction.Obstruction

namespace Anchor.CrossBoundary
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

abbrev Qubit := Sq (Fin 2)
abbrev Rows := Fin 4 → Qubit

def P : Qubit := !![1,0;0,0]
def Q : Qubit := !![0,0;0,1]
def mix (t : ℝ) : Qubit := !![((1/2 : ℚ) : ℂ),t;t,((1/2 : ℚ) : ℂ)]
def X : Rows := ![P, mix ((1/4:ℚ) : ℝ), mix ((-1/4:ℚ) : ℝ), mix 0]
def Y : Rows := ![P, mix ((1/8:ℚ) : ℝ), mix ((1/8:ℚ) : ℝ), mix 0]
def f (i : Fin 3) : Fin 4 := i.succ
def z : Fin 3 → ℂ := ![1,1,-2]

theorem centerKernel : KernelProj P Q := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two]
  · intro v hv
    have hv0 := congrFun hv 0
    simp [P,mulVec,dotProduct,Fin.sum_univ_two] at hv0
    funext i
    fin_cases i <;> simp [Q,mulVec,dotProduct,Fin.sum_univ_two,hv0]

theorem centerState : P.PosSemidef ∧ P.trace = 1 := by
  refine ⟨?_,by simp [P,trace_fin_two]⟩
  let x : Fin 2 → ℂ := ![1,0]
  have he : P = vecMulVec x (star x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,x,vecMulVec]
  rw [he]
  exact posSemidef_vecMulVec_self_star x

lemma mixState (t : ℝ) (ht : -1/4 ≤ t) (ht' : t ≤ 1/4) :
    (mix t).PosDef ∧ (mix t).trace = 1 := by
  refine ⟨?_,by norm_num [mix,trace_fin_two]⟩
  let u : Fin 2 → ℂ := ![1,1]
  let v : Fin 2 → ℂ := ![1,-1]
  have hd : mix t = (1/4 : ℝ) • (1 : Qubit) +
      (1/8 + t/2) • vecMulVec u (star u) + (1/8 - t/2) • vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mix, u, v, vecMulVec, Matrix.one_apply, Complex.real_smul] <;> ring
  rw [hd]
  exact ((PosDef.one.smul (by norm_num : 0 < (1/4 : ℝ))).add_posSemidef
    ((posSemidef_vecMulVec_self_star u).smul (by linarith : 0 ≤ 1/8 + t/2))).add_posSemidef
    ((posSemidef_vecMulVec_self_star v).smul (by linarith : 0 ≤ 1/8 - t/2))

theorem outerStates (i : Fin 3) :
    ((X (f i)).PosDef ∧ (X (f i)).trace = 1) ∧ ((Y (f i)).PosDef ∧ (Y (f i)).trace = 1) := by
  fin_cases i <;> constructor <;> apply mixState <;> norm_num

theorem states (i : Fin 4) :
    ((X i).PosSemidef ∧ (X i).trace = 1) ∧ ((Y i).PosSemidef ∧ (Y i).trace = 1) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨centerState,centerState⟩
  · obtain ⟨⟨a,b⟩,c,d⟩ := outerStates j
    exact ⟨⟨a.posSemidef,b⟩, c.posSemidef,d⟩

theorem noncommuting : X 1 * P ≠ P * X 1 ∧ X 2 * P ≠ P * X 2 := by
  constructor <;> intro h <;> have e := congrArg (fun M : Qubit => M 0 1) h <;>
    norm_num [X,P,mix,Matrix.mul_apply,Fin.sum_univ_two] at e

theorem outerBlocks (i : Fin 3) :
    Q * X (f i) * Q = (1/2 : ℝ) • Q ∧ Q * Y (f i) * Q = (1/2 : ℝ) • Q := by
  have b (t : ℝ) : Q * mix t * Q = (1/2 : ℝ) • Q := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [Q,mix,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul]
  fin_cases i <;> constructor <;> apply b

theorem outerTests {α : Type} (g : (Fin 3 → Qubit) → α) :
    g (fun i => Q * X (f i) * Q) = g (fun i => Q * Y (f i) * Q) := by
  exact congrArg g (funext fun i => (outerBlocks i).1.trans (outerBlocks i).2.symm)

def residual (Z : Rows) : Qubit := ∑ i, z i • (Z (f i) * Q)

theorem sourceRelation : residual X = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [residual, X, f, z, mix, Q, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.succ]

theorem targetResidual : residual Y = !![0,1/4;0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [residual, Y, f, z, mix, Q, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.succ]

lemma residualEntry (Z : Rows) :
    (residual Z 0 1).re = (Z (f 0) 0 1).re + (Z (f 1) 0 1).re - 2 * (Z (f 2) 0 1).re := by
  norm_num [residual,z,Q,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma upperEntry (Z : Rows) (i : Fin 3) :
    |(Z (f i) 0 1).re - (Y (f i) 0 1).re| ≤ 2 * halfTrace (Z (f i) - Y (f i)) := by
  exact (Complex.abs_re_le_norm ((Z (f i) - Y (f i)) 0 1)).trans
    (entryBound (Z (f i) - Y (f i)) 0 1)

theorem residualDeviation (Z : Rows) {δ : ℝ}
    (hd : ∀ i : Fin 3, halfTrace (Z (f i) - Y (f i)) ≤ δ) :
    |(residual Z 0 1).re - 1/4| ≤ 8 * δ := by
  have h (i : Fin 3) := abs_le.mp ((upperEntry Z i).trans
    (mul_le_mul_of_nonneg_left (hd i) (by norm_num : 0 ≤ (2:ℝ))))
  have hz := residualEntry Y
  rw [targetResidual] at hz
  norm_num at hz
  rw [residualEntry]
  apply abs_le.mpr
  constructor <;> linarith [h 0,h 1,h 2]

theorem stable (Z : Rows)
    (hd : ∀ i : Fin 3, halfTrace (Z (f i) - Y (f i)) < 1/32) :
    residual Z ≠ 0 := by
  have h (i : Fin 3) := abs_lt.mp ((upperEntry Z i).trans_lt
    (mul_lt_mul_of_pos_left (hd i) (by norm_num : 0 < (2:ℝ))))
  have hz := residualEntry Y
  rw [targetResidual] at hz
  norm_num at hz
  intro he
  have hn := residualEntry Z
  rw [he] at hn
  norm_num at hn
  linarith [h 0,h 1,h 2]

theorem exactResidual : residual Y ≠ 0 := by
  intro h
  rw [targetResidual] at h
  have ht := congrArg (fun M : Qubit => M 0 1) h
  norm_num at ht

def Returns (Z : Rows) : Prop :=
  ∃ (G L : Type) (_ : Fintype G) (_ : Fintype L) (K : Fin 4 → Sq G)
      (U : L → Sq (Fin 2 × G)),
    (∀ i, (K i).PosSemidef) ∧ (∀ i, (K i).trace = 1) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    ∀ i, act U (X i ⊗ₖ K i) = Z i ⊗ₖ K i

theorem forced (Z : Rows) (ho : Z 0 = P) (hr : Returns Z) : residual Z = 0 := by
  classical
  obtain ⟨G,L,fg,fl,K,U,hk,ht,hs,eq⟩ := hr
  have hq : KernelProj (Z 0) Q := ho.symm ▸ centerKernel
  have h := necessary (X := X) (Y := Z) (P := Q) (Q := Q) (A := Q) 0 f
    (fun _ => 1/2) (fun i => (states i).1.1) centerKernel hq
    (fun _ => by norm_num) (fun i => (outerBlocks i).1) hk ht hs eq
  exact h.2 z sourceRelation

theorem noExact : ¬ Returns Y :=
  fun hr => exactResidual (forced Y rfl hr)

theorem noNear (Z : Rows) (ho : Z 0 = P)
    (hd : ∀ i : Fin 3, halfTrace (Z (f i) - Y (f i)) < 1/32) :
    ¬ Returns Z :=
  fun hr => stable Z hd (forced Z ho hr)

theorem noRadius (Z : Rows) (ho : Z 0 = P) {δ : ℝ} (hδ : δ < 1/32)
    (hd : ∀ i : Fin 3, halfTrace (Z (f i) - Y (f i)) ≤ δ) :
    ¬ Returns Z := noNear Z ho fun i => (hd i).trans_lt hδ

theorem crossBoundary :
    (∀ i, Q * X (f i) * Q = (1/2 : ℝ) • Q ∧ Q * Y (f i) * Q = (1/2 : ℝ) • Q) ∧
    residual X = 0 ∧ residual Y ≠ 0 ∧ ¬ Returns Y ∧
    (∀ Z : Rows, Z 0 = P → (∀ i : Fin 3, halfTrace (Z (f i) - Y (f i)) < 1/32) →
      ¬ Returns Z) :=
  ⟨outerBlocks,sourceRelation,exactResidual,noExact,noNear⟩

end Anchor.CrossBoundary
