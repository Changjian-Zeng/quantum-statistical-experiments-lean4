import PartialSpectrum
import UnitSpectrum
import ReadOrder
noncomputable section
namespace RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] {Γ : CPTPMap D O} {X : Sq D} {Y : Sq O}
    {N : ℕ} {s g v f y : ℝ}

def GridEstimate (Γ : CPTPMap D O) (X : Sq D) (Y : Sq O) (N : ℕ) (g s : ℝ) : Prop :=
  ∀ (T : Sq D), T.PosSemidef →
    ∀ (R : D → Sq D) (r : D → ℝ) (A : O → Sq O) (a : O → ℝ),
      ProjectionFamily R → (∀ i, (R i).trace.re = 1) → (∀ i, 0 ≤ r i) →
      ProjectionFamily A → (∀ i, (A i).trace.re = 1) → (∀ i, 0 ≤ a i) →
      binEval R r = X*T*Xᴴ → binEval A a = Y*(Γ.apply T)*Yᴴ →
      Signed s (exp (-s*(g/4*N)) * traceSize A a s) (momentSize r s)

def RegularInput (A : (D × J) → Sq (D × J)) (a : D × J → ℝ) (s f : ℝ) : Prop :=
  ∃ (F E : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype E)
    (W : E → Matrix (D × J) F ℂ) (H : Sq F) (m : D × J → ℝ),
    H.PosSemidef ∧ (∀ i, 0 < m i) ∧ (∑ e, (W e)ᴴ*W e = 1) ∧
    (∑ e, W e*(W e)ᴴ = binEval A m) ∧
    (∀ e, W e * H = binEval A (fun i => (m i)^(s-1)*a i) * W e) ∧
    (binEval A (fun i => (m i)^s*a i)).trace.re = f

def TraceTest (Γ : CPTPMap D O) (X : Sq D) (Y : Sq O) (S : J → Sq J)
    (d : J → ℝ) (M : O → Sq O) (m : O → ℝ) (s f y : ℝ) : Prop :=
  ∃ (T : Sq D) (A : (D × J) → Sq (D × J)) (a : D × J → ℝ),
    T.PosSemidef ∧ ProjectionFamily A ∧ (∀ i, (A i).trace.re = 1) ∧
    (∀ i, 0 ≤ a i) ∧ RegularInput A a s f ∧
    X*T*Xᴴ = weightedPartial (binEval S (fun j => (d j)^s)) (binEval A a) ∧
    (binEval M (fun i => (m i)^s) * (Y*(Γ.apply T)*Yᴴ)).trace.re = y

theorem read_test {S : J → Sq J} {d : J → ℝ} {M : O → Sq O} {m : O → ℝ}
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (net : GridEstimate Γ X Y N g s)
    (sp : ProjectionFamily S) (st : ∀ j, (S j).trace.re = 1)
    (hd : ∀ i, 0 < d i) (dp : 0 < ∑ i, d i) (leak : ∑ i, d i ≤ exp (-g*N))
    (mp : ProjectionFamily M) (hm : ∀ i, 0 < m i)
    (hv : 0 < v) (tot : (binEval M m).trace.re = v)
    (test : TraceTest Γ X Y S d M m s f y) :
    Signed s (exp (-s*((g/4-g)*N + log v))*y) f := by
  obtain ⟨T,A,a,tp,ap,at',ha,reg,diag,yt⟩ := test
  obtain ⟨F,E,ff,df,fe,W,H,c,hp,hc,hw,wm,inter,ft⟩ := reg
  have src := regular_read hu ne hc ha ap at' hp hw wm inter
  rw [ft] at src
  obtain ⟨R,r,rp,rt,hr,er⟩ := unit_spectrum (tp.mul_mul_conjTranspose_same X)
  obtain ⟨Q,u,qp,qt,hq,eq⟩ := unit_spectrum ((Γ.apply_posSemidef tp).mul_mul_conjTranspose_same Y)
  have part := partial_bound ap rp sp at' rt st hd ha dp rfl hs hu ne (er.trans diag)
  have tgt := weighted_trace qp mp hm hq hv tot hs hu ne
  have cmp := net T tp R r Q u rp rt hr qp qt hq er eq
  have pos : 0 ≤ momentSize r s := rpow_nonneg
    (Finset.sum_nonneg fun i _ => rpow_nonneg (hr i) _) _
  rw [← yt,← eq]
  exact account hv dp leak pos tgt cmp part src

end RegularBridge
#print axioms RegularBridge.GridEstimate
#print axioms RegularBridge.RegularInput
#print axioms RegularBridge.TraceTest
#print axioms RegularBridge.read_test
