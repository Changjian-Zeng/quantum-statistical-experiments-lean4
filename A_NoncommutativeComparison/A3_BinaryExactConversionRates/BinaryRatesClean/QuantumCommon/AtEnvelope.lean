import QuantumCommon.AtSlice
import QuantumCommon.AtReturnLimit
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I]
    {Z : Fin 2 → Sq I} {X : ℝ → ℝ → ℝ} {M : Sq I} {s x y : ℝ}

def AtEnvelope (M : Sq I) (s x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
      (U : D → Sq (Fin n → I)) (r w S : D → ℝ),
      AtSlice (tensorPowerMat M n) U r w ∧
      Fintype.card D ≤ ((n+1)^(Fintype.card I ^ 2))^3 ∧
      (∀ i, w i * (r i)^s = exp (-S i/2)) ∧
      (∀ i, n*x ≤ S i) ∧ (∃ i, S i ≤ n*x + 2*log (Fintype.card D))

theorem AtEnvelope.le (h : AtEnvelope M s x) (k : AtEnvelope M s y)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : y ≤ x := by
  refine atReturn_limit 1 1 (Fintype.card I) (Fintype.card I) x y 0 ?_
  intro N
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨D,fi,ne,U,r,w,S,h₀,hD,hS,_,g,hg⟩ := h n hn
  obtain ⟨J,fj,nj,V,q,b,T,h₁,hJ,hT,hj,_⟩ := k n hn
  obtain ⟨j,he⟩ := h₀.compare h₁ hs hS hT g
  refine ⟨n,1,Fintype.card D,Fintype.card J,Nat.le_succ _,hn,Nat.one_pos,
    Fintype.card_pos,Fintype.card_pos,by simpa using hD,by simpa using hJ,?_⟩
  rw [Nat.mul_one]
  linarith only [he,hg,hj j]

theorem AtRead.envelope (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    AtEnvelope (atKernel Z u v) ((u+v)/2) (X u v) := by
  intro n hn
  obtain ⟨D,fi,ne,s',P,E,a,c,h,hc,hb⟩ := hx n hn
  have ht := h.slice (fcBlock_state hZ n) u v
  rw [atKernel_tensor hZ] at ht
  exact ⟨D,fi,ne,_,_,_,_,ht,hc,h.entry u v,hb u v hu hv⟩

omit [DecidableEq I] in
theorem AtEnvelope.ne (h : AtEnvelope M s x) : M ≠ 0 := by
  obtain ⟨D,fi,ne,U,r,w,S,hs,_,_,_,i,_⟩ := h 1 Nat.one_pos
  intro hm
  have hz : tensorPowerMat M 1 = 0 := by
    ext a b : 1
    simp [tensorPowerMat,hm]
  have e := hs.hv i
  rw [hz,Matrix.mul_zero,trace_zero] at e
  exact (mul_pos (hs.hr i) (hs.hw i)).ne' (by exact_mod_cast e.symm)

end QuantumCommon
