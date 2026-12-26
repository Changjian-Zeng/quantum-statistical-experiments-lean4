import MarkedBlock

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {N a b : ℕ} {β r : ℝ}

/-- The shift includes the environment dimension. Every witness is chosen for the entire pair. -/
def Realizable (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) (s : ℝ) : Prop :=
  ∃ (H O F E U : Type) (_ : Fintype H) (_ : DecidableEq H)
    (_ : Fintype O) (_ : DecidableEq O) (_ : Fintype F) (_ : DecidableEq F)
    (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
    (_ : Fintype U) (_ : DecidableEq U)
    (D : Fin 2 → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, DecidableEq (D i))
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (K : E → Matrix U F ℂ) (C t : ℝ),
    InputData Z Y n m C t A X J B R₀ K ∧ t + log (Fintype.card E) ≤ s

/-- Fix the accuracy before choosing a witness. No upper bound on its length is needed. -/
theorem select_length (hβ : 0 < β) (hr : 0 ≤ r) (hab : r*a < b) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, M ≤ N → ∃ j : ℕ,
      log 2 < j*β ∧ η*N < j*β ∧ r * (↑(N*a+j) : ℝ) < ↑(N*b) := by
  let δ := ((b:ℝ)-r*a)/(r+1)
  have dp : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have eq : δ*(r+1) = (b:ℝ)-r*a := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u,hu⟩ := exists_nat_gt (log 2/(δ*β))
  obtain ⟨v,hv⟩ := exists_nat_gt (r/δ)
  refine ⟨δ*β,mul_pos dp hβ, u+v+1, Nat.succ_pos _,?_⟩
  intro N hn
  have hi : log 2 < N*(δ*β) :=
    (div_lt_iff₀ (mul_pos dp hβ)).mp (hu.trans_le (Nat.cast_le.mpr (by omega)))
  have hj : r < N*δ := (div_lt_iff₀ dp).mp (hv.trans_le (Nat.cast_le.mpr (by omega)))
  let j := ⌊(N:ℝ)*δ⌋₊ + 1
  have jl : (N:ℝ)*δ < j := by
    simpa [j] using Nat.lt_floor_add_one ((N:ℝ)*δ)
  have ju : (j:ℝ) ≤ N*δ+1 := by
    simpa [j] using add_le_add_left (Nat.floor_le (show 0 ≤ (N:ℝ)*δ by positivity)) (1:ℝ)
  have jh := mul_lt_mul_of_pos_right jl hβ
  refine ⟨j,by linarith,by linarith,?_⟩
  push_cast
  linarith only [congrArg (fun x : ℝ => N*x) eq, mul_le_mul_of_nonneg_left ju hr,hj]

theorem rate_from_lengths [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b)
    (blocks : ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M →
      ∃ N : ℕ, M ≤ N ∧ Realizable Z Y (N*a) (N*b) (η*N))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨β,hβ,hd⟩ := fcSample_detect hz h₀ h₁
  obtain ⟨η,he,M,hM,sel⟩ := select_length hβ hr hab
  obtain ⟨N,hN,w⟩ := blocks η he M hM
  obtain ⟨j,sep,gap,ratio⟩ := sel N hN
  obtain ⟨H,O,F,E,U,fh,dh,fo,doo,ff,df,fe,de,ne,fu,du,D,fd,dd,A,X,J,B,R₀,K,C,t,h,ht⟩ := w
  exact marked_rate h hz hy hnz hny h₀ h₁ ha hb (hM.trans_le hN) hcmp hβ hd sep
    (ht.trans_lt gap) hr ratio

end TernaryLift
#print axioms TernaryLift.Realizable
#print axioms TernaryLift.select_length
#print axioms TernaryLift.rate_from_lengths
