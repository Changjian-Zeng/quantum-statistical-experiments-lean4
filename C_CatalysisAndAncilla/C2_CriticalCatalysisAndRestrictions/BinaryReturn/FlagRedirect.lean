import FlagFlow
import FlagFill

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {S : Finset J}
  {X : Matrix I I ℂ} {U : Matrix O O ℂ} {a : J → ℝ}

def traffic (a : J → ℝ) (X : Matrix I I ℂ) (K : J → J → R → Matrix O I ℂ)
    (j k : J) : Matrix O O ℂ := a j • applyFamily (K j k) X

omit [DecidableEq O] [DecidableEq J] in
theorem traffic_flow (K : J → J → R → Matrix O I ℂ) (h : FlagRow a X U K) :
    Flow a U (traffic a X K) :=
  ⟨h.targetMass,fun j k => (family_pos (K j k) h.positive).smul (h.weights j),
    flag_flux a X U K h,h.output⟩

variable (K : J → J → R → Matrix O I ℂ) (D : ↥(Sᶜ) → S → Matrix O O ℂ)

def redirect (j k : S) : R ⊕ (↥(Sᶜ) × R × O × O) → Matrix O I ℂ :=
  Sum.elim (K j k) fun t => atom (CFC.sqrt (D t.1 k)) (K j t.1 t.2.1) t.2.2

omit [Fintype I] in
theorem redirect_tp (hp : ∀ l k, (D l k).PosSemidef)
    (hm : ∀ l, ∑ k, (D l k).trace.re = 1)
    (tp : ∀ j : S, ∑ l, ∑ r, (K j l r)ᴴ * K j l r = 1) (j : S) :
    ∑ k : S, ∑ z, (redirect K D j k z)ᴴ * redirect K D j k z = 1 := by
  simp only [redirect,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  rw [← tp j,← Finset.sum_add_sum_compl S,Finset.sum_coe_sort S
    (fun k => ∑ r, (K j k r)ᴴ * K j k r)]
  congr 1
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm,← Finset.sum_coe_sort (Sᶜ) (fun l => ∑ r, (K j l r)ᴴ * K j l r)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Fintype.sum_prod_type] using prepare_gram (D l) (hp l) (hm l) (K j l r)

omit [DecidableEq I] in
theorem redirect_action (hp : ∀ l k, (D l k).PosSemidef) (hx : X.PosSemidef)
    (j k : S) :
    applyFamily (redirect K D j k) X =
    applyFamily (K j k) X + ∑ l : ↥(Sᶜ), (applyFamily (K j l) X).trace.re • D l k := by
  simp only [applyFamily,redirect,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type,Matrix.trace_sum,Complex.re_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun r _ => prepare_action (D l k) (hp l k) (K j l r) X hx

omit [DecidableEq I] in
theorem redirect_row (hp : ∀ l k, (D l k).PosSemidef) (hx : X.PosSemidef)
    (hf : Flow a U (traffic a X K)) (B : S → Matrix O O ℂ)
    (dist : ∀ k : S, escape S (traffic a X K) • B k = incoming S (traffic a X K) k)
    (color : ∀ l : ↥(Sᶜ), a l = 0 ∨ D l = B) (k : S) :
    ∑ j : S, a j • applyFamily (redirect K D j k) X = a k • U := by
  let f := traffic a X K
  have first (j : S) (l : ↥(Sᶜ)) :
      a j • ((applyFamily (K j l) X).trace.re • D l k) = (f j l).trace.re • B k := by
    have e : (f j l).trace.re = a j * (applyFamily (K j l) X).trace.re := by
      simp only [f,traffic,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rw [smul_smul,← e]
    rcases color l with z|z
    · rw [show f j l = 0 from hf.zero j l z]
      simp
    rw [z]
  simp only [redirect_action K D hp hx,smul_add,Finset.smul_sum,first,
    Finset.sum_add_distrib,← Finset.sum_smul]
  have e : ∑ j : S, ∑ l : ↥(Sᶜ), (f j l).trace.re = escape S f := by
    unfold escape
    rw [← Finset.sum_coe_sort S (fun j => ∑ l ∈ Sᶜ, (f j l).trace.re)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort (Sᶜ) (fun l => (f j l).trace.re)
  rw [e,dist]
  change (∑ j : S, f j k) + (∑ j ∈ Sᶜ, f j k) = _
  rw [Finset.sum_coe_sort S (fun j => f j k),Finset.sum_add_sum_compl]
  exact hf.cols k

end FlagCompletion
