import AtomRealScale

noncomputable section
namespace NearForms
open JointGrid RayForms CongruentForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 1100000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} {a θ : ℝ} {n : ℕ} {J : Type} [Fintype J]

theorem real_bound_nonzero [Nonempty J] (h : Ordinary c g)
    (p : FixedLayers c X Y a θ) (hn : 0 < n)
    (v : J → Atom c X Y n) (r : J → ℝ) (hr : ∀ i, r i ≠ 0)
    (total : (∑ i, r i • (v i).gram) = 1) :
    (a ^ n) ^ θ ≤ ∑ i, |r i| * (v i).mass θ := by
  let u (i : J) := atom_scale h (v i) (abs_pos.mpr (hr i))
  let σ (i : J) : ℝ := if 0 ≤ r i then 1 else -1
  have sign (i : J) : σ i = 1 ∨ σ i = -1 := by
    unfold σ
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have eq (i : J) : σ i * |r i| = r i := by
    unfold σ
    by_cases hi : 0 ≤ r i
    · rw [ite_eq_left hi, one_mul, abs_of_nonneg hi]
    · rw [ite_eq_right hi, neg_one_mul, abs_of_neg (lt_of_not_ge hi), neg_neg]
  have sum : (∑ i, σ i • (u i).gram) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) total
    unfold u
    rw [atom_scale_gram, smul_smul, eq]
  let w : Layer X Y n J :=
    ⟨fun i => (u i).U, σ, fun i => (u i).b, fun i => (u i).s, sign, sum,
      fun i => (u i).positive, fun i => (u i).bound, fun i => (u i).nn,
      fun i => (u i).order⟩
  have k := p n hn J w (fun i => (u i).valid)
  change (a ^ n) ^ θ ≤ ∑ i, (u i).mass θ at k
  exact k.trans_eq (Finset.sum_congr rfl fun i _ =>
    atom_scale_mass h (v i) (abs_pos.mpr (hr i)) θ)

theorem real_bound (h : Ordinary c g) [Nonempty X.D] (p : FixedLayers c X Y a θ)
    (hn : 0 < n) (v : J → Atom c X Y n) (r : J → ℝ)
    (total : (∑ i, r i • (v i).gram) = 1) :
    (a ^ n) ^ θ ≤ ∑ i, |r i| * (v i).mass θ := by
  classical
  let S := Finset.univ.filter (fun i => r i ≠ 0)
  have active (i : ↥S) : r i.val ≠ 0 := (Finset.mem_filter.mp i.property).2
  have cut {R : Type} [AddCommMonoid R] (f : J → R) (hf : ∀ i, r i = 0 → f i = 0) :
      (∑ i : ↥S, f i.val) = ∑ i, f i := by
    change (∑ i ∈ S.attach, f i.val) = ∑ i, f i
    rw [Finset.sum_attach]
    refine Finset.sum_subset (Finset.subset_univ S) fun i hi he => hf i ?_
    by_contra ne
    exact he (Finset.mem_filter.mpr ⟨hi, ne⟩)
  have sum : (∑ i : ↥S, r i.val • (v i.val).gram) = 1 :=
    (cut (fun i => r i • (v i).gram) (by intro i hi; rw [hi, zero_smul])).trans total
  have ne : Nonempty ↥S := by
    let _ : Nonempty ↥(typeSet X.D n) := (type_nonempty X.D n).to_subtype
    by_contra! e
    exact one_ne_zero (show (1 : Sq ↥(typeSet X.D n)) = 0 by simpa using sum.symm)
  have k := real_bound_nonzero h p hn (fun i : ↥S => v i.val) (fun i => r i.val) active sum
  exact k.trans_eq (cut (fun i => |r i| * (v i).mass θ)
    (by intro i hi; rw [hi, abs_zero, zero_mul]))

end NearForms

#print axioms NearForms.real_bound_nonzero
#print axioms NearForms.real_bound
