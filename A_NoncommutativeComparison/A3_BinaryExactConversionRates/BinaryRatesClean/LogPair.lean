import TopLaw

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Real
variable {R T : Packet L → ℝ}

theorem inhabited_sum (h : Nonempty X.D) (Y : Packet L) : Nonempty (X.sum Y).D :=
  h.map (fun i => Sum.inl i)

theorem inhabited_prod (h : Nonempty X.D) (k : Nonempty Y.D) : Nonempty (X.prod Y).D :=
  h.map2 Prod.mk k

theorem pair_estimate {z δ : ℝ} (p : 0 < z) (h : max 1 (z*z) ≤ exp δ*z) :
    |log z| ≤ δ := by
  obtain ⟨a,b⟩ := max_le_iff.mp h
  have q := (mul_le_mul_iff_left₀ p).mp b
  have f := log_le_log zero_lt_one a
  rw [log_one,log_mul (exp_pos _).ne' p.ne', log_exp] at f
  exact abs_le.mpr ⟨by linarith, (log_le_iff_le_exp p).mpr q⟩

theorem pair_single (r : TopLaw R) (W : Packet L) (nw : Nonempty W.D) :
    ∃ U V : Packet L, Nonempty U.D ∧ Nonempty V.D ∧ R U = R V ∧
      ∀ T : Packet L → ℝ, TopLaw T → ∀ δ : ℝ, T V ≤ exp δ * T U →
        |log (R W) - log (T W)| ≤ δ := by
  have p := r.pos W nw
  let U := stretchBy (fun _ => (R W)⁻¹) (fun _ => inv_pos.mpr p) W
  let O := Packet.one L
  have no : Nonempty O.D := ⟨()⟩
  have nu : Nonempty U.D := nw
  have nd := inhabited_prod (X:=U) (Y:=U) nu nu
  have hu : R U = 1 := (r.scale W nw _ (inv_pos.mpr p)).trans (inv_mul_cancel₀ p.ne')
  refine ⟨U,O.sum (U.prod U),nu,inhabited_sum (X:=O) no _,?_,?_⟩
  · rw [r.add O _ no nd,r.mul U U nu nu,hu,show R O = 1 from r.one,one_mul,max_self]
  intro T t δ h
  rw [t.add O _ no nd,t.mul U U nu nu, show T O = 1 from t.one] at h
  have e := pair_estimate (t.pos U nu) h
  have q : T U = (R W)⁻¹ * T W := t.scale W nw _ (inv_pos.mpr p)
  rw [q,log_mul (inv_ne_zero p.ne') (t.pos W nw).ne',log_inv,neg_add_eq_sub,abs_sub_comm] at e
  exact e

end ExteriorPowers
#print axioms ExteriorPowers.inhabited_sum
#print axioms ExteriorPowers.inhabited_prod
#print axioms ExteriorPowers.pair_estimate
#print axioms ExteriorPowers.pair_single
