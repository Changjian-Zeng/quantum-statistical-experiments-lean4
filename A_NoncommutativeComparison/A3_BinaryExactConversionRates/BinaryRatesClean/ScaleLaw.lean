import OrdinaryLaw

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {L D : Type} [Fintype D] [DecidableEq D] {X Y : L → Sq D}
    {c : L → ℝ} {g : Packet L → ℝ}

def formScale (x : L → ℝ) (P : Packet L) : Packet L :=
  packetOf (fun i => exp (x i) • P.val i) (fun i => (P.hp i).smul (exp_pos _))

variable [Fintype L]

theorem ordinary_reindex (h : Ordinary c g) {P Q : Packet L} (e : P.D ≃ Q.D)
    (he : ∀ i, (Q.val i).submatrix e e = P.val i) : g P = g Q := by
  refine h.unitary P Q (permute e)ᴴ (by rw [conjTranspose_conjTranspose,permute_coiso])
    (by rw [conjTranspose_conjTranspose,permute_iso]) (fun i => ?_)
  rw [← he,← permute_sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,
    permute_iso,Matrix.one_mul]

theorem scale_ordinary (h : Ordinary c g) (x : L → ℝ) (P : Packet L) :
    g (formScale x P) = exp (∑ i, x i * c i) * g P := by
  rw [← h.scalar,← h.mul]
  symm
  refine ordinary_reindex h (Equiv.punitProd P.D) (fun i => ?_)
  change (exp (x i) • P.val i).submatrix (Equiv.punitProd P.D) (Equiv.punitProd P.D) =
    (exp (x i) • (1:Sq Unit)) ⊗ₖ P.val i
  rw [smul_kronecker]
  ext ⟨u,a⟩ ⟨v,b⟩ : 1
  rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
    Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
  rfl

theorem scale_uniform (h : Ordinary c g) (P : Packet L) {t : ℝ} (ht : 0 < t) :
    g (packetOf (fun i => t • P.val i) (fun i => (P.hp i).smul ht)) =
      t ^ (∑ i, c i) * g P := by
  have e := scale_ordinary h (fun _ => log t) P
  rw [← Finset.mul_sum,← rpow_def_of_pos ht] at e
  unfold formScale at e
  simpa only [exp_log ht] using e

theorem ordinary_bound (h : Ordinary c g) (x : L → ℝ)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (le : ∀ i, X i ≤ exp (x i) • Y i) :
    g (packetOf X hx) ≤ exp (∑ i, x i * c i) * g (packetOf Y hy) := by
  rw [← scale_ordinary h]
  exact h.mono hx (fun i => (hy i).smul (exp_pos (x i))) le

theorem ordinary_bounds (h : Ordinary c g) (x : L → ℝ)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (lo : ∀ i, exp (-x i) • Y i ≤ X i) (hi : ∀ i, X i ≤ exp (x i) • Y i) :
    exp (-(∑ i, x i * c i)) * g (packetOf Y hy) ≤ g (packetOf X hx) ∧
      g (packetOf X hx) ≤ exp (∑ i, x i * c i) * g (packetOf Y hy) := by
  refine ⟨?_,ordinary_bound h x hx hy hi⟩
  have e := scale_ordinary h (fun i => -x i) (packetOf Y hy)
  simp only [neg_mul,Finset.sum_neg_distrib] at e
  rw [← e]
  exact h.mono (fun i => (hy i).smul (exp_pos (-x i))) hx lo

theorem ordinary_log_bounds [Nonempty D] (h : Ordinary c g) (x : L → ℝ)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (lo : ∀ i, exp (-x i) • Y i ≤ X i) (hi : ∀ i, X i ≤ exp (x i) • Y i) :
    |log (g (packetOf X hx)) - log (g (packetOf Y hy))| ≤ ∑ i, x i * c i := by
  obtain ⟨l,u⟩ := ordinary_bounds h x hx hy lo hi
  have xp := h.pos (packetOf X hx) ‹Nonempty D›
  have yp := h.pos (packetOf Y hy) ‹Nonempty D›
  have a := log_le_log (mul_pos (exp_pos _) yp) l
  have b := log_le_log xp u
  rw [log_mul (exp_pos _).ne' yp.ne',log_exp] at a b
  exact abs_le.mpr ⟨le_sub_iff_add_le.mpr a,sub_le_iff_le_add.mpr b⟩

end CongruentForms
#print axioms CongruentForms.formScale
#print axioms CongruentForms.ordinary_reindex
#print axioms CongruentForms.scale_ordinary
#print axioms CongruentForms.scale_uniform
#print axioms CongruentForms.ordinary_bound
#print axioms CongruentForms.ordinary_bounds
#print axioms CongruentForms.ordinary_log_bounds
