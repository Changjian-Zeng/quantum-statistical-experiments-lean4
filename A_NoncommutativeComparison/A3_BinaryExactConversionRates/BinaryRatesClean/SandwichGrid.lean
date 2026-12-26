import GridConclusion

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open RegularBridge (GridEstimate SignedNode Signed massPower unit_spectrum eval_intertwine
  momentSize traceSize eval_unit_trace)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {a b : ℕ} {r : ℝ}

def traceRoot (X : Sq I) (s : ℝ) : ℝ :=
  ((massPower X ((1-s)⁻¹)).trace.re)^((1:ℝ)/((1-s)⁻¹))

theorem trace_root_eval {P : I → Sq I} {v : I → ℝ} (p : ProjectionFamily P)
    (hv : ∀ i, 0 ≤ v i) (s : ℝ) :
    traceRoot (binEval P v) s = traceSize P v s := by
  classical
  have hp : (binEval P v).PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    (atAngle_proj_pos (p.herm i) (p.idem i)).smul (hv i)
  have eq : massPower (binEval P v) ((1-s)⁻¹) = binEval P (fun i => (v i)^((1-s)⁻¹)) := by
    rw [massPower,dite_eq_left hp]
    let R := (unit_spectrum hp).choose
    let x := (unit_spectrum hp).choose_spec.choose
    obtain ⟨q,_,_,h⟩ := (unit_spectrum hp).choose_spec.choose_spec
    have c : (1:Sq I) * binEval R x = binEval P v * 1 := by
      rw [Matrix.one_mul,Matrix.mul_one]
      exact h
    simpa only [Matrix.one_mul,Matrix.mul_one] using eval_intertwine p q c (fun u => u^((1-s)⁻¹))
  rw [traceRoot,eq,traceSize]

/-- The comparison concerns every positive input to one channel. -/
def Sandwich (Γ : CPTPMap I G) (A : Sq I) (B : Sq G) (s t : ℝ) : Prop :=
  ∀ T : Sq I, T.PosSemidef →
    Signed s (exp (-s*t) * traceRoot (B * Γ.apply T * Bᴴ) s) (traceRoot (A*T*Aᴴ) s)

theorem sandwich_iff {Γ : CPTPMap I G} {A : Sq I} {B : Sq G} {s η : ℝ} {N : ℕ} :
    Sandwich Γ A B s (η*N) ↔ GridEstimate Γ A B N (4*η) s := by
  have eq {P : I → Sq I} {x : I → ℝ} (p : ProjectionFamily P)
      (pt : ∀ i, (P i).trace.re = 1) (hx : ∀ i, 0 ≤ x i) :
      traceRoot (binEval P x) s = momentSize x s := by
    rw [trace_root_eval p hx,traceSize,eval_unit_trace pt,momentSize]
  have ht : 4*η/4 = η := by ring
  constructor
  · intro k T h P x Q y p pt hx q _ hy e f
    have z := k T h
    rw [← e,← f,eq p pt hx,trace_root_eval q hy] at z
    rwa [ht]
  · intro k T h
    obtain ⟨P,x,p,pt,hx,e⟩ := unit_spectrum (h.mul_mul_conjTranspose_same A)
    obtain ⟨Q,y,q,qt,hy,f⟩ := unit_spectrum ((Γ.apply_posSemidef h).mul_mul_conjTranspose_same B)
    have z := k T h P x Q y p pt hx q qt hy e f
    rw [ht] at z
    rwa [← e,← f,eq p pt hx,trace_root_eval q hy]

theorem rate_of_sandwich [Nonempty G] (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b) (hm : HasMeet Y)
    {u : Charts (fcBlock Z a)} {v : Charts (fcBlock Y b)} {k₀ : ℕ}
    (supply : ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M →
      ∃ N : ℕ, M ≤ N ∧ ∃ Γ : CPTPMap (Fin N → u.F) (Fin N → v.F),
        ∀ i s, SignedNode (1/k) s → Sandwich Γ
          (tensorPowerMat (CFC.sqrt (u.form i s)) N)
          (tensorPowerMat (CFC.sqrt (v.form i s)) N) s (η*N))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  refine rate_from_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm
    (u := u) (v := v) (k₀ := k₀) ?_ hr hab
  intro k hk ht η hη M hm'
  obtain ⟨N,hn,Γ,net⟩ := supply k hk ht η hη M hm'
  exact ⟨N,hn,Γ,fun i s hs => sandwich_iff.mp (net i s hs)⟩

#check rate_of_sandwich

end WordFixed
#print axioms WordFixed.traceRoot
#print axioms WordFixed.trace_root_eval
#print axioms WordFixed.Sandwich
#print axioms WordFixed.sandwich_iff
#print axioms WordFixed.rate_of_sandwich
