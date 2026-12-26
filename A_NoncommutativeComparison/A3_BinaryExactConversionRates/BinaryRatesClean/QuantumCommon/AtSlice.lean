import QuantumCommon.AtValue
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J]

structure AtSlice (M : Sq I) (U : D → Sq I) (r w : D → ℝ) : Prop where
  hr : ∀ i, 0 < r i
  hw : ∀ i, 0 < w i
  hp : ∀ i, U i*(U i)ᴴ*U i=U i
  ht : ∀ i, ((U i)ᴴ*U i).trace=(r i:ℂ)
  hv : ∀ i, ((U i)ᴴ*M).trace=((r i*w i:ℝ):ℂ)
  eq : M=∑ i, (w i:ℂ) • U i

variable {M : Sq I} {U : D → Sq I} {V : J → Sq I} {r w : D → ℝ} {q b : J → ℝ}

theorem AtSlice.bound [DecidableEq I] (h : AtSlice M U r w) (k : AtSlice M V q b) (g : D) :
    r g*w g ≤ ∑ j, b j * min (r g) (q j) := by
  have e := h.hv g
  rw [k.eq] at e
  have e' := congrArg norm e
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_pos (h.hr g) (h.hw g)).le,
      Matrix.mul_sum,trace_sum] at e'
  rw [← e']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (k.hw j).le]
  have hb := atForward_partial (h.hp g) (k.hp j)
  rw [h.ht,k.ht,Complex.ofReal_re,Complex.ofReal_re] at hb
  exact mul_le_mul_of_nonneg_left hb (k.hw j).le

theorem AtSlice.compare [DecidableEq I] [Nonempty J] (h : AtSlice M U r w)
    (k : AtSlice M V q b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    {S : D → ℝ} {T : J → ℝ}
    (hf : ∀ j, w j*(r j)^s = exp (-S j/2)) (hg : ∀ j, b j*(q j)^s = exp (-T j/2))
    (i : D) : ∃ j, T j ≤ S i+2*log (Fintype.card J) := by
  have hc : (r i*w i)^1 ≤ ∑ f : Fin 1 → J, (∏ l, b (f l))*min ((r i)^1) (∏ l, q (f l)) := by
    simp only [pow_one,Fin.prod_univ_one]
    have e := h.bound k i
    rw [← (Equiv.funUnique (Fin 1) J).sum_comp (fun j => b j * min (r i) (q j))] at e
    exact e
  simpa using atReturn_compare Nat.one_pos (h.hr i) (h.hw i) k.hr k.hw hs (hf i) hg hc

def atKernel [DecidableEq I] (Z : Fin 2 → Sq I) (u v : ℝ) :=
  atAnglePower (Z 0) u * atAnglePower (Z 1) v

theorem AtAngleTags.slice [DecidableEq I] {Z s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I}
    {E : D → Sq I} {a : Fin 2 → D → ℝ} {c : D → ℝ} (h : AtAngleTags Z s P E a c)
    (hZ : ∀ i, IsQuantumState (Z i)) (u v : ℝ) :
    AtSlice (atKernel Z u v) (fun g => atAngleU (E g) (P 1 g) (c g))
      (fun g => (E g).trace.re) (atWeight a c u v) :=
  ⟨fun g => (h.ha g).trace_pos,h.weight_pos u v,fun g => (h.ha g).partial,
    fun g => (h.ha g).mass_id,h.read hZ u v,h.expand hZ u v⟩

theorem atKernel_tensor [DecidableEq I] {Z : Fin 2 → Sq I}
    (hZ : ∀ i, IsQuantumState (Z i)) (n : ℕ) (u v : ℝ) :
    atKernel (fcBlock Z n) u v = tensorPowerMat (atKernel Z u v) n := by
  simp only [atKernel,fcBlock,atAngle_power_tensor (hZ _).1,tensorPowerMat_mul]

end QuantumCommon
