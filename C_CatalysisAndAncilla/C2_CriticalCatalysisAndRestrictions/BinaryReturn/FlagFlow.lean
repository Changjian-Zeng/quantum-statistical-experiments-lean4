import FlagSlopes

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1300000

variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] {a : J → ℝ}
  {U : Matrix O O ℂ} {f : J → J → Matrix O O ℂ}

/-- A normalized row of a finite flag experiment, with zero weights allowed. -/
structure Flow (a : J → ℝ) (U : Matrix O O ℂ) (f : J → J → Matrix O O ℂ) : Prop where
  tr : U.trace = 1
  pos : ∀ j k, (f j k).PosSemidef
  rows : ∀ j, ∑ k, (f j k).trace.re = a j
  cols : ∀ k, ∑ j, f j k = a k • U

def incoming (S : Finset J) (f : J → J → Matrix O O ℂ) (k : J) :=
  ∑ j ∈ Sᶜ, f j k

def escape (S : Finset J) (f : J → J → Matrix O O ℂ) :=
  ∑ j ∈ S, ∑ k ∈ Sᶜ, (f j k).trace.re

namespace Flow

variable (h : Flow a U f) {S : Finset J}

include h
theorem balance (S : Finset J) :
    ∑ k ∈ S, (incoming S f k).trace.re = escape S f := by
  have col (k : J) : ∑ j, (f j k).trace.re = a k := by
    rw [← Complex.re_sum,← Matrix.trace_sum,h.cols k,Matrix.trace_smul,h.tr]
    simp
  simp only [incoming,Matrix.trace_sum,Complex.re_sum,escape]
  apply add_left_cancel (a := ∑ k ∈ S, ∑ j ∈ S, (f j k).trace.re)
  conv_lhs => rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_add_sum_compl,Finset.sum_add_sum_compl,
    col,h.rows]

omit [DecidableEq J] in
theorem zero (j k : J) (e : a k = 0) : f j k = 0 := by
  have z := h.cols k
  rw [e,zero_smul] at z
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h.pos i k).nonneg)).mp z j
    (Finset.mem_univ _)

theorem distribution (ne : S.Nonempty) :
    ∃ B : S → Matrix O O ℂ, (∀ k, (B k).PosSemidef) ∧
      (∑ k, (B k).trace.re = 1) ∧ ∀ k, escape S f • B k = incoming S f k := by
  have p (k : J) : (incoming S f k).PosSemidef :=
    (Finset.sum_nonneg fun j _ => (h.pos j k).nonneg).posSemidef
  have t (k : J) := Complex.nonneg_iff.mp (p k).trace_nonneg
  have e := h.balance S
  have r : 0 ≤ escape S f := e ▸ Finset.sum_nonneg fun k _ => (t k).1
  rcases r.eq_or_lt with z | z
  · have nu : Nonempty O := by
      by_contra q
      let _ : IsEmpty O := ⟨fun i => q ⟨i⟩⟩
      have a := h.tr
      simp [trace] at a
    obtain ⟨i⟩ := nu
    obtain ⟨k,hk⟩ := ne
    classical
    let k₀ : S := ⟨k,hk⟩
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

end Flow

end FlagCompletion
