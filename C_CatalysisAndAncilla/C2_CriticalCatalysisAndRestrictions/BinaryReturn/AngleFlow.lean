import AngleRows

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R]

structure Row (a : J → ℝ) (X : J → Matrix I I ℂ) (U : J → Matrix O O ℂ)
    (K : J → J → R → Matrix O I ℂ) : Prop where
  weights : ∀ j, 0 ≤ a j
  pos : ∀ j, (X j).PosSemidef
  src : ∀ j, 0 < a j → (X j).trace = 1
  dst : ∀ j, 0 < a j → (U j).trace = 1
  tp : ∀ j, ∑ k, ∑ r, (K j k r)ᴴ * K j k r = 1
  act : ∀ k, ∑ j, a j • applyFamily (K j k) (X j) = a k • U k

def flux (a : J → ℝ) (X : J → Matrix I I ℂ) (K : J → J → R → Matrix O I ℂ)
    (j k : J) := a j • applyFamily (K j k) (X j)

namespace Row

variable {a : J → ℝ} {X : J → Matrix I I ℂ} {U : J → Matrix O O ℂ}
  {K : J → J → R → Matrix O I ℂ} (h : Row a X U K) {S : Finset J}

include h
omit [DecidableEq J] [DecidableEq O] in
theorem positive (j k : J) : (flux a X K j k).PosSemidef :=
  (family_pos (K j k) (h.pos j)).smul (h.weights j)

omit [DecidableEq J] [DecidableEq O] in
theorem rows (j : J) : ∑ k, (flux a X K j k).trace.re = a j := by
  rcases (h.weights j).eq_or_lt with z|p
  · simp [flux,← z]
  have g : ∑ k, (applyFamily (K j k) (X j)).trace = 1 := by
    simp only [applyFamily,Matrix.trace_sum,Matrix.trace_mul_cycle _ (X j)]
    simp only [← Matrix.trace_sum,← Matrix.sum_mul,h.tp j,one_mul,h.src j p]
  simp only [flux,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,← Finset.mul_sum,
    ← Complex.re_sum,g,Complex.one_re,mul_one]

omit [DecidableEq J] [DecidableEq O] in
theorem cols (k : J) : ∑ j, (flux a X K j k).trace.re = a k := by
  rw [← Complex.re_sum,← Matrix.trace_sum]
  unfold flux
  rw [h.act k,trace_smul]
  rcases (h.weights k).eq_or_lt with z|p
  · simp [← z]
  simp [h.dst k p]

omit [DecidableEq O] in
theorem balance (S : Finset J) :
    ∑ k ∈ S, (incoming S (flux a X K) k).trace.re = escape S (flux a X K) := by
  let f := flux a X K
  simp only [incoming,Matrix.trace_sum,Complex.re_sum,escape]
  apply add_left_cancel (a := ∑ k ∈ S, ∑ j ∈ S, (f j k).trace.re)
  conv_lhs => rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_add_sum_compl,Finset.sum_add_sum_compl,
    h.rows,h.cols]

omit [DecidableEq J] [DecidableEq O] in
theorem zero (j k : J) (e : a k = 0) : flux a X K j k = 0 := by
  have z := h.act k
  rw [e,zero_smul] at z
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h.positive i k).nonneg)).mp z j
    (Finset.mem_univ _)

theorem distribution (ne : S.Nonempty) (active : ∀ j : S, 0 < a j) :
    ∃ B : S → Matrix O O ℂ, (∀ k, (B k).PosSemidef) ∧
      (∑ k, (B k).trace.re = 1) ∧
      ∀ k, escape S (flux a X K) • B k = incoming S (flux a X K) k := by
  let f := flux a X K
  have p (k : J) : (incoming S f k).PosSemidef :=
    (Finset.sum_nonneg fun j _ => (h.positive j k).nonneg).posSemidef
  have t (k : J) := Complex.nonneg_iff.mp (p k).trace_nonneg
  have e := h.balance S
  have r : 0 ≤ escape S f := e ▸ Finset.sum_nonneg fun k _ => (t k).1
  rcases r.eq_or_lt with z|z
  · obtain ⟨k,hk⟩ := ne
    let k₀ : S := ⟨k,hk⟩
    have nu : Nonempty O := by
      by_contra q
      let _ : IsEmpty O := ⟨fun i => q ⟨i⟩⟩
      have a := h.dst _ (active k₀)
      simp [trace] at a
    obtain ⟨i⟩ := nu
    refine ⟨fun l => if l = k₀ then labelPoint i else 0,?_,?_,?_⟩
    · intro l
      dsimp only
      split
      · exact point_positive i
      exact PosSemidef.zero
    · simp [apply_ite Matrix.trace,point_trace,apply_ite Complex.re]
    intro l
    rw [← z,zero_smul,eq_comm]
    apply (p l).trace_eq_zero_iff.mp
    exact Complex.ext ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (t j).1)).mp
      (e.trans z.symm) l l.property) (t l).2.symm
  refine ⟨fun k => (escape S f)⁻¹ • incoming S f k,
    fun k => (p k).smul (inv_pos.mpr z).le,?_,fun k => smul_inv_smul₀ z.ne' _⟩
  simp only [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,← Finset.mul_sum]
  rw [Finset.sum_coe_sort S (fun i => (incoming S f i).trace.re),e,inv_mul_cancel₀ z.ne']

end Row
end FlagAngles
