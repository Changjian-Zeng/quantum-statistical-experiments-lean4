import ChartTensor
import ReadScale

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2600000

variable {I F U : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype U] {Z : Fin 2 → Sq I} {k : ℕ} {s : ℝ}

theorem trace_state_cut {X : Sq I} {J : Matrix I F ℂ} (hx : IsQuantumState X)
    (hj : Jᴴ * J = 1) : (Jᴴ * X * J).trace.re ≤ 1 := by
  have pj : (1 - J * Jᴴ).PosSemidef := by
    apply atAngle_proj_pos
    · simp [Matrix.IsHermitian]
    · have a : J*Jᴴ*(J*Jᴴ) = J*Jᴴ := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ,hj,Matrix.mul_one]
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,a,sub_self,sub_zero]
  have r := (Complex.nonneg_iff.mp (positive_trace_product pj hx.1).1).1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,hx.2,Complex.sub_re,Complex.one_re] at r
  rw [Matrix.trace_mul_cycle]
  exact sub_nonneg.mp r

omit [DecidableEq I] [DecidableEq F] in
theorem trace_cut_eval (R : Sq F) (J : Matrix I F ℂ) (E : U → Sq I) (v : U → ℝ) :
    (R * (Jᴴ * (∑ m, (v m : ℂ) • E m) * J)).trace.re =
      ∑ m, (R * (Jᴴ * E m * J)).trace.re * v m := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul,
    mul_comm]

theorem chart_mass_bound (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (i : Fin 2) (lo : -1 < s) (ne : s ≠ 0) {A : u.F → Sq u.F} {m : u.F → ℝ}
    (p : ProjectionFamily A) (tr : ∀ j, (A j).trace.re = 1)
    (e : binEval A m = u.form i s) :
    (∑ j, m j ^ (-1/s)) ≤ 1 := by
  obtain ⟨L,hl⟩ := WordFixed.single_floor (hz i)
  obtain ⟨U,fu,v,E,a,et,_⟩ := u.spectrum hz i hl
  let J := u.J i
  have hj : Jᴴ * J = 1 := u.j_iso i
  let w (j : u.F) (l : U) := (A j * (Jᴴ * E l * J)).trace.re
  have pos (j : u.F) (l : U) : 0 ≤ w j l :=
    (Complex.nonneg_iff.mp (positive_trace_product
      (atAngle_proj_pos (p.herm j) (p.idem j))
      ((atAngle_proj_pos (a.herm l) (a.idem l)).conjTranspose_mul_mul_same J)).1).1
  have tot (j : u.F) : ∑ l, w j l = 1 := by
    unfold w
    rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,
      ← Matrix.mul_sum,et,Matrix.mul_one,hj,Matrix.mul_one,tr]
  have eq (j : u.F) : m j = ∑ l, w j l * v l ^ (-s) := by
    rw [← projection_read p tr m j,e,WordFixed.Charts.form,a.power (u.state hz i).1,
      atAngleEval,show -2*s/2 = -s by ring]
    exact trace_cut_eval (A j) J E (fun l => v l ^ (-s))
  have bound (j : u.F) : m j ^ (-1/s) ≤ (A j * (Jᴴ * u.X i * J)).trace.re := by
    have t := trace_cut_eval (A j) J E v
    rw [a.expand] at t
    rw [eq,t]
    exact label_scalar a.pos (pos j) (tot j) lo.le ne
  have su := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,p.total,Matrix.one_mul] at su
  exact su.trans (trace_state_cut (u.state hz i) hj)

theorem chart_to_unit (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (hk : 2 ≤ k) :
    Across (powerAt k) (chartPacket u hz hk).val (Packet.one (Slots k)).val := by
  cases isEmpty_or_nonempty u.F with
  | inl h =>
    exact empty_across (powerAt k) (factorAt u k) (fun _ => (1:Sq Unit))
  | inr h =>
    let e : u.F ≃ Unit × u.F := (Equiv.punitProd u.F).symm
    let r := Equiv.refl Unit
    have cut (Z : Sq u.F) : ((1:Sq Unit) ⊗ₖ Z).submatrix e e = Z := by
      ext x y : 1
      change (1:Sq Unit) () () * Z x y = Z x y
      rw [Matrix.one_apply_eq,one_mul]
    refine ⟨relabel e r (partialChannel Unit u.F),?_⟩
    intro l
    let s := powerAt k l
    obtain ⟨lo,hi,ne⟩ : -1 < s ∧ s < 1 ∧ s ≠ 0 := slots_open hk l
    have hp := chart_definite u hz l.1 s
    obtain ⟨A,m,_,p,tr,hm,_,em,_⟩ := joint_spectrum hp hp.posSemidef rfl
    let d (j : u.F) := m j ^ (-1/s)
    have hd (j : u.F) : 0 < d j := rpow_pos_of_pos (hm j) _
    have up : (∑ j, d j) ≤ 1 := chart_mass_bound u hz l.1 lo ne p tr em
    have lp : 0 < ∑ j, d j := Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty
    have a := (drop_full p tr hd lo hi ne (1 : Sq Unit)).move hi e r
    rw [cut] at a
    let g (j : u.F) := d j ^ (-s/2)
    have pg := eval_definite (x := g)
      (fun j => (atAngle_proj_pos (p.herm j) (p.idem j)).nonneg) p.total
      (fun j => rpow_pos_of_pos (hd j) _)
    have eg : (binEval A g)^2 = u.form l.1 s := by
      rw [sq,spectral_mul p,← em]
      congr 1
      funext j
      unfold g d
      rw [← rpow_add (hd j),← rpow_mul (hm j).le,
        show (-1/s)*(-s/2 + -s/2) = 1 by field_simp; ring,rpow_one]
    change Full _ (CFC.sqrt (u.form l.1 s)) (1:Sq Unit) s 0
    rw [← eg,CFC.sqrt_sq _ pg.posSemidef.nonneg]
    exact a.mono (log_nonpos lp.le up)

theorem chart_le_one (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (hk : 2 ≤ k) {f : Packet (Slots k) → ℝ} (rd : Reading (powerAt k) f) :
    f (chartPacket u hz hk) ≤ 1 :=
  (rd.mono (chart_to_unit u hz hk)).trans_eq rd.one

end JointGrid
#print axioms JointGrid.trace_state_cut
#print axioms JointGrid.trace_cut_eval
#print axioms JointGrid.chart_mass_bound
#print axioms JointGrid.chart_to_unit
#print axioms JointGrid.chart_le_one