import AngleFlow

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R]
  {a : J → ℝ} {X : J → Matrix I I ℂ} {U : J → Matrix O O ℂ}
  {S : Finset J}
variable (K : J → J → R → Matrix O I ℂ) (D : ↥(Sᶜ) → S → Matrix O O ℂ)

theorem redirect_moving (hp : ∀ l k, (D l k).PosSemidef)
    (hf : Row a X U K) (B : S → Matrix O O ℂ)
    (dist : ∀ k : S, escape S (flux a X K) • B k = incoming S (flux a X K) k)
    (color : ∀ l : ↥(Sᶜ), a l = 0 ∨ D l = B) (k : S) :
    ∑ j : S, a j • applyFamily (redirect K D j k) (X j) = a k • U k := by
  let f := flux a X K
  have first (j : S) (l : ↥(Sᶜ)) :
      a j • ((applyFamily (K j l) (X j)).trace.re • D l k) = (f j l).trace.re • B k := by
    have e : (f j l).trace.re = a j * (applyFamily (K j l) (X j)).trace.re := by
      simp only [f,flux,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rw [smul_smul,← e]
    rcases color l with z|z
    · rw [show f j l = 0 from hf.zero j l z]
      simp
    rw [z]
  simp only [redirect_action K D hp (hf.pos _),smul_add,Finset.smul_sum,first,
    Finset.sum_add_distrib,← Finset.sum_smul]
  have e : ∑ j : S, ∑ l : ↥(Sᶜ), (f j l).trace.re = escape S f := by
    unfold escape
    rw [← Finset.sum_coe_sort S (fun j => ∑ l ∈ Sᶜ, (f j l).trace.re)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort (Sᶜ) (fun l => (f j l).trace.re)
  rw [e,dist]
  change (∑ j : S, f j k) + (∑ j ∈ Sᶜ, f j k) = _
  rw [Finset.sum_coe_sort S (fun j => f j k),Finset.sum_add_sum_compl]
  exact hf.act k


theorem normalized (hp : ∀ l k, (D l k).PosSemidef)
    (hm : ∀ l, ∑ k, (D l k).trace.re = 1)
    (ne : S.Nonempty) (pos : ∀ j : S, 0 < a j)
    (hf : Row a X U K) (B : S → Matrix O O ℂ)
    (dist : ∀ k : S, escape S (flux a X K) • B k = incoming S (flux a X K) k)
    (color : ∀ l : ↥(Sᶜ), a l = 0 ∨ D l = B) :
    ∃ b : S → ℝ, (∀ j, 0 < b j) ∧ ∑ j, b j = 1 ∧
      Row b (fun j => X j) (fun k => U k) (redirect K D) := by
  let z := ∑ i ∈ S, a i
  have p : 0 < z := Finset.sum_pos (fun i hi => pos ⟨i,hi⟩) ne
  have q (i : S) := mul_pos (inv_pos.mpr p) (pos i)
  refine ⟨fun i => z⁻¹ * a i,q,?_,⟨fun j => (q j).le,fun j => hf.pos j,
    fun j _ => hf.src j (pos j),fun j _ => hf.dst j (pos j),
    redirect_tp K D hp hm (fun j => hf.tp j),?_⟩⟩
  · rw [← Finset.mul_sum,Finset.sum_coe_sort,inv_mul_cancel₀ p.ne']
  intro k
  simp only [mul_smul,← Finset.smul_sum,redirect_moving K D hp hf B dist color k]

end FlagAngles
