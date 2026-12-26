import PowerCompose

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def north (b : Bool) : ℂ := if b then 0 else 1

def south (d : ℂ) (b : Bool) : ℂ :=
  if b then (Real.sqrt (1-‖d‖^2) : ℂ) else d

theorem north_unit : rayInner north north = 1 := by simp [rayInner,north]

theorem pair (d : ℂ) : rayInner north (south d) = d := by simp [rayInner,north,south]

theorem south_unit {d : ℂ} (h : ‖d‖ ≤ 1) : rayInner (south d) (south d) = 1 := by
  have a : 0 ≤ 1-‖d‖^2 := by nlinarith [norm_nonneg d]
  have k : star d * d = ((‖d‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    rfl
  have t (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp
  rw [rayInner,Fintype.sum_bool]
  simp only [south,ite_true,ite_false,Bool.false_eq_true,t,k,
    ← Complex.ofReal_mul,Real.mul_self_sqrt a,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one]

def Peak (p : Table X Y U V) : Prop :=
  (∀ j, ‖rayInner (p.u j) (p.v j)‖ ≤ 1) ∧
    ∃ k, ‖rayInner (p.u k) (p.v k)‖ = 1

theorem peak_exists (p : Table X Y U V) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    ∃ t : Table X Y U V, Peak t := by
  have ne : (Finset.univ : Finset p.J).Nonempty := by
    by_contra h
    have k := p.ma
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at k
    exact zero_ne_one k
  let d := fun j => rayInner (p.u j) (p.v j)
  obtain ⟨k,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖d j‖) ne
  have np : Nonempty p.J := ⟨k⟩
  let c : ℂ := ((‖d k‖ : ℝ) : ℂ)⁻¹
  have a : 0 < ‖d k‖ := norm_pos_iff.mpr (p.nz k)
  have cn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr a.ne')
  have n (i : p.J) : ‖c*d i‖ = ‖d i‖ / ‖d k‖ := by
    rw [norm_mul,show c = ((‖d k‖ : ℝ) : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg a.le,
      div_eq_mul_inv,mul_comm]
  have h (i : p.J) : ‖c*d i‖ ≤ 1 := by rw [n,div_le_one a]; exact hi i (Finset.mem_univ _)
  let w := fun _ : p.J => north
  let z := fun i : p.J => south (c*d i)
  have l (i : p.J) : rayInner (w i) (w i) = 1 := north_unit
  have r (i : p.J) : rayInner (z i) (z i) = 1 := south_unit (h i)
  have g (i : p.J) : rayInner (w i) (z i) = c*d i := pair _
  obtain ⟨M,f,b⟩ := replace_pairs p.left p.right hx hy tx ty tu tv p.ha p.hb p.unitL p.unitR
    w z l r c g
  have nz (i : p.J) : rayInner (w i) (z i) ≠ 0 := by
    rw [g]
    exact mul_ne_zero cn (p.nz i)
  refine ⟨⟨p.J,p.R × (Unit ⊕ I × Bool),p.a,p.b,w,z,M,p.ha,p.hb,p.ma,p.mb,l,r,nz,f,b⟩,?_⟩
  change (∀ j, ‖rayInner (w j) (z j)‖ ≤ 1) ∧ ∃ i, ‖rayInner (w i) (z i)‖ = 1
  exact ⟨fun j => by rw [g]; exact h j,⟨k,by rw [g,n,div_self a.ne']⟩⟩

end FlagPowers
