import PeakDegree

noncomputable section
namespace PacketSystems.PeakExtension
open JointGrid CongruentForms QuantumCommon PacketSystems.Lift OrderFamily PositiveCharacters Real
open scoped Classical
set_option maxHeartbeats 1000000
variable {T : Type} {F : System T → ℝ}

open Matrix QCert
variable [Fintype T]

theorem separating_rays (T : Type) [Fintype T] :
    ∃ (Z : States T) (a b : T → ℝ) (ha : Strict a) (hb : Strict b),
      Function.Injective Z.val.val.val ∧
      mass Z = state (ray a ha) + state (ray b hb) := by
  let e := Fintype.equivFin T
  let a (i : T) := (((e i).val : ℝ)+2)⁻¹
  let b (i : T) := 1-a i
  have ha : Strict a := fun i => inv_pos.mpr (by positivity)
  have hb : Strict b := fun i => sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (e i).val]))
  let Z : States T := ⟨stack (ray a ha) (ray b hb), fun i => by
    change (fromBlocks (a i • (1 : Sq Unit)) 0 0 (b i • (1 : Sq Unit))).trace = 1
    rw [flag_trace,weight_trace,weight_trace,← Complex.ofReal_add,show a i + b i = 1 by unfold b;ring,Complex.ofReal_one]⟩
  refine ⟨Z,a,b,ha,hb,?_,rfl⟩
  intro i j eq
  change fromBlocks (a i • (1 : Sq Unit)) 0 0 (b i • (1 : Sq Unit)) =
    fromBlocks (a j • (1 : Sq Unit)) 0 0 (b j • (1 : Sq Unit)) at eq
  have v := congrArg (fun M => M (Sum.inl ()) (Sum.inl ())) eq
  have h : a i = a j := by simpa [Matrix.smul_apply,Complex.real_smul] using v
  apply e.injective
  apply Fin.ext
  simpa [a] using h

theorem separating_positive {X : States T} {f : States T → ℝ} (h : Stable X f)
    {Z : States T} (hz : Function.Injective Z.val.val.val) : 0 < f Z := by
  obtain ⟨n,hn⟩ := mass_cover Z hz X
  rw [← mass_many] at hn
  have v := h.mono _ _ hn
  rw [h.many_value,h.unit] at v
  by_contra! ne
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ne]

theorem nontrivial_weights {X : States T} {f : States T → ℝ}
    (hf : Stable X f) (hs : ∀ A B, F (A+B) = max (F A) (F B))
    (he : ∀ Z, F (mass Z) = f Z) {w : T → ℝ}
    (sw : ∑ i, w i = 0) (q : Formula (scalarRead (fun x => exp (F x))) w) :
    ∃ b, 0 < w b := by
  obtain ⟨Z,a,b,ha,hb,hz,mz⟩ := separating_rays T
  have j := separating_positive hf hz
  by_contra! neg
  have z : ∀ i, w i = 0 := by
    intro i
    apply (neg i).eq_of_not_lt
    intro hi
    exact (Finset.sum_neg' (s := Finset.univ) (f := w) (fun i _ => neg i)
      ⟨i,Finset.mem_univ _,hi⟩).ne sw
  have l (v : T → ℝ) (hv : Strict v) : F (state (ray v hv)) = 0 := by
    have u := (q v hv).2
    rw [scalar_value _ hv,log_exp] at u
    simpa only [z,zero_mul,Finset.sum_const_zero] using u
  rw [← he,mz,hs,l a ha,l b hb,max_self] at j
  exact lt_irrefl _ j

end PacketSystems.PeakExtension
