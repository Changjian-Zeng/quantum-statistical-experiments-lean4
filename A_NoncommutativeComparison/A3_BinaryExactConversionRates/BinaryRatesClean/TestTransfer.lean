import ExtraTrace
import SourceRead
import TargetTrace
noncomputable section
namespace RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

def Signed (s x y : ℝ) : Prop := (0 < s → x ≤ y) ∧ (s < 0 → y ≤ x)

theorem Signed.trans {s x y z : ℝ} (h : Signed s x y) (k : Signed s y z) : Signed s x z :=
  ⟨fun e => (h.1 e).trans (k.1 e),fun e => (k.2 e).trans (h.2 e)⟩

theorem Signed.scale {s x y c : ℝ} (h : Signed s x y) (hc : 0 ≤ c) :
    Signed s (c*x) (c*y) :=
  ⟨fun e => mul_le_mul_of_nonneg_left (h.1 e) hc,fun e => mul_le_mul_of_nonneg_left (h.2 e) hc⟩

theorem account {s g v w f y a b c : ℝ} {N : ℕ}
    (hv : 0 < v) (hw : 0 < w) (low : w ≤ exp (-g*N)) (hb : 0 ≤ b)
    (tgt : Signed s (v^(-s)*y) a)
    (net : Signed s (exp (-s*(g/4*N))*a) b)
    (part : Signed s (w^(-s)*b) c)
    (src : Signed s c f) :
    Signed s (exp (-s*((g/4-g)*N + log v))*y) f := by
  have l := log_le_log hw low
  rw [log_exp] at l
  have d : Signed s (exp (-s*(-g*N))*b) (w^(-s)*b) := by
    rw [rpow_def_of_pos hw]
    exact ⟨fun sp => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hb,
      fun sn => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hb⟩
  have k := (((tgt.scale (exp_pos (-s*(g/4*N))).le).trans net).scale
    (exp_pos (-s*(-g*N))).le).trans (d.trans (part.trans src))
  rw [rpow_def_of_pos hv,← mul_assoc,← mul_assoc,← exp_add,← exp_add] at k
  convert k using 2
  congr 2
  ring

def momentSize {I : Type} [Fintype I] (x : I → ℝ) (s : ℝ) :=
  (∑ i, x i ^ ((1-s)⁻¹)) ^ ((1:ℝ)/((1-s)⁻¹))

def traceSize {I V : Type} [Fintype I] [Fintype V] (P : V → Sq I) (x : V → ℝ) (s : ℝ) :=
  ((binEval P (fun j => (x j)^((1-s)⁻¹))).trace.re) ^ ((1:ℝ)/((1-s)⁻¹))

theorem sample_bound {I U V J K D T : Type} [Fintype I] [DecidableEq I]
    [Fintype U] [Fintype V] [Fintype J] [Fintype K] [Fintype D] [Fintype T]
    {N : ℕ} {g s v : ℝ} {a : D → ℝ} {m : V → ℝ} {l : U → ℝ}
    {x : T → ℝ} {y : K → ℝ} {d : J → ℝ} {q : K → J → D → ℝ}
    {A : U → Sq I} {M : V → Sq I}
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 ≤ l i)
    (pa : ProjectionFamily A) (pm : ProjectionFamily M)
    (hv : 0 < v) (tot : (binEval M m).trace.re = v)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i)
    (dp : 0 < ∑ i, d i) (leak : ∑ i, d i ≤ exp (-g*N))
    (hq : ∀ k j i, 0 ≤ q k j i) (row : ∀ k j, ∑ i, q k j i = 1)
    (col : ∀ i, ∑ k, ∑ j, q k j i = 1)
    (diag : ∀ k, y k = ∑ j, ∑ i, q k j i * ((d j)^s * a i))
    (mass : momentSize a s = momentSize x s)
    (net : Signed s (exp (-s*(g/4*N)) * traceSize A l s) (momentSize y s)) :
    Signed s (exp (-s*((g/4-g)*N + log v)) *
      ((binEval M (fun j => (m j)^s)) * binEval A l).trace.re) (∑ i, x i) := by
  have t := weighted_trace pa pm hm hl hv tot hs hu ne
  have k := extra_trace hd ha hq dp rfl row col hs hu ne
  have b : Signed s ((∑ i, d i)^(-s)*momentSize y s) (momentSize a s) := by
    rw [funext diag]
    exact k
  rw [mass] at b
  have yp (i : K) : 0 ≤ y i := by
    rw [diag]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun r _ =>
      mul_nonneg (hq _ _ _) (mul_nonneg (rpow_nonneg (hd _).le _) (ha _))
  have yp' : 0 ≤ momentSize y s := rpow_nonneg
    (Finset.sum_nonneg fun i _ => rpow_nonneg (yp i) _) _
  exact account hv dp leak yp' t net b (source_read hx hu ne)

end RegularBridge
#print axioms RegularBridge.Signed
#print axioms RegularBridge.Signed.trans
#print axioms RegularBridge.Signed.scale
#print axioms RegularBridge.account
#print axioms RegularBridge.momentSize
#print axioms RegularBridge.traceSize
#print axioms RegularBridge.sample_bound
