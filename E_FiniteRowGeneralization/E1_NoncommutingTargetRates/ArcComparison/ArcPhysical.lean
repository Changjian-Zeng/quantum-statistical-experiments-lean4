import ArcMonotone
import FlagChannel

/-! The physical hypotheses on positive definite experiments, with arbitrary row weights. -/
noncomputable section
namespace ArcFamily
open Matrix QCert QuantumCommon BlockDiagMemory RegularBridge WordFixed WindowBridge ArcOrder
open JointGrid CongruentForms PeakForms ExteriorPowers CircleRead TargetForms SingleSign Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

/-- Zero-dimensional packets are allowed. The same channel acts on each row. -/
structure Physical (c : L → ℝ) (g : Packet L → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  total : ∑ i, c i = 1
  pos : ∀ X : Packet L, Nonempty X.D → 0 < g X
  add : ∀ X Y, g (X.sum Y) = g X + g Y
  mul : ∀ X Y, g (X.prod Y) = g X * g Y
  scalar : ∀ x, g (scalarInput x) = exp (∑ i, x i * c i)
  unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 →
    (∀ i, U * X.val i = Y.val i * U) → g X = g Y
  channel : ∀ X Y : Packet L, Exact X.val Y.val → g X ≤ g Y

theorem Physical.move (a : Physical c g) {X Y : Packet L} (e : X.D ≃ Y.D)
    (h : ∀ i, (Y.val i).submatrix e e = X.val i) : g X = g Y := by
  symm
  refine a.unitary Y X (permute e) (permute_iso e) (permute_coiso e) fun i => ?_
  rw [← h i, ← permute_sandwich, Matrix.mul_assoc _ (permute e)ᴴ, permute_iso,
    Matrix.mul_one]

theorem Physical.stretch (a : Physical c g) (X : Packet L) {t : ℝ} (ht : 0 < t) :
    g (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) = t * g X := by
  have b : g (scalarInput (fun _ => log t)) = t := by
    rw [a.scalar, ← Finset.mul_sum, a.total, mul_one, exp_log ht]
  refine Eq.trans ?_ ((a.mul (scalarInput (fun _ => log t)) X).trans (congrArg (· * g X) b))
  symm
  refine a.move (Equiv.punitProd X.D) fun i => ?_
  change (t • X.val i).submatrix (Equiv.punitProd X.D) (Equiv.punitProd X.D) =
    (exp (log t) • (1 : Sq Unit)) ⊗ₖ X.val i
  rw [exp_log ht, smul_kronecker]
  ext ⟨u, k⟩ ⟨v, j⟩ : 1
  rw [submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, kronecker_apply,
    Subsingleton.elim u v, Matrix.one_apply_eq, one_mul]
  rfl

theorem Physical.ordinary (a : Physical c g) : Ordinary c g := by
  refine ⟨a.nonneg, a.total.symm ▸ one_pos, a.pos, a.add, a.mul, a.scalar, a.unitary, ?_⟩
  intro E _ _ X Y px py le
  cases isEmpty_or_nonempty E with
  | inl empty =>
    exact (a.move (X := packetOf X px) (Y := packetOf Y py)
      (Equiv.refl E) (fun _ => Matrix.ext fun i _ => isEmptyElim (show E from i))).le
  | inr ne =>
    let A := packetOf X px
    let B := packetOf Y py
    have pb : 0 < g B := a.pos B ne
    by_contra! bad
    change g B < g A at bad
    let t := g A / g B
    have ht : 1 < t := (one_lt_div pb).mpr bad
    have pt := one_pos.trans ht
    let C := packetOf (fun i => t • Y i) (fun i => (py i).smul pt)
    have pd (i : L) : (t • Y i - X i).PosDef := by
      have e : t • Y i - X i = (t - 1) • Y i + (Y i - X i) := by
        rw [sub_smul, one_smul]; abel
      rw [e]
      exact ((py i).smul (sub_pos.mpr ht)).add_posSemidef (Matrix.le_iff.mp (le i))
    let D := packetOf (fun i => t • Y i - X i) pd
    have map : Exact (A.sum D).val C.val := by
      refine ⟨JointLift.foldChannel E, fun i => ?_⟩
      exact (JointLift.fold_apply (fromBlocks (X i) 0 0 (t • Y i - X i))).trans
        (add_sub_cancel (X i) (t • Y i))
    have h := a.channel _ _ map
    have eq : g C = g A := (a.stretch B pt).trans (div_mul_cancel₀ _ pb.ne')
    rw [a.add, eq] at h
    exact (lt_add_of_pos_right (g A) (a.pos D ne)).not_ge h

theorem value_mul (s : Partition c) (X Y : Packet L) :
    value s (X.prod Y) = value s X * value s Y := by
  rw [value_trace, value_trace, value_trace, compatible_product (operator_compatible s)]
  change ((operator s X) ⊗ₖ (operator s Y)).trace.re = _
  rw [trace_kronecker, Complex.mul_re]
  have h := (Complex.nonneg_iff.mp ((operator_compatible s).pos X).posSemidef.trace_nonneg).2
  rw [← h, zero_mul, sub_zero]

theorem value_one (s : Partition c) : value s (Packet.one L) = 1 := by
  let X := Packet.one L
  have pos := (trace_law one_pos (operator_compatible s)).pos X (inferInstanceAs (Nonempty Unit))
  have eq : value s X = value s (X.prod X) := by
    let e : X.D ≃ (X.prod X).D := (Equiv.punitProd Unit).symm
    symm
    refine (trace_law one_pos (operator_compatible s)).unitary _ _ (permute e)
      (permute_iso e) (permute_coiso e) fun i => ?_
    have hx : X.val i = 1 := rfl
    have hy : (X.prod X).val i = 1 := Matrix.one_kronecker_one
    rw [hx, hy, Matrix.one_mul, Matrix.mul_one]
  rw [value_mul] at eq
  exact mul_left_cancel₀ pos.ne' (eq.symm.trans (mul_one _).symm)

theorem value_scalar (s : Partition c) (total : ∑ i, c i = 1) (x : L → ℝ) :
    value s (scalarInput x) = exp (∑ i, x i * c i) := by
  have e := read_weight s total (scalarInput x) (Packet.one L) (1 : Sq Unit) x
    (by
      intro l
      change (exp (x l) • (1 : Sq Unit)) * 1 = exp (x l) • ((1 : Sq Unit) * 1)
      rw [Matrix.mul_one, Matrix.mul_one])
  erw [Matrix.mul_one, Matrix.one_mul] at e
  have b := value_one s
  rw [value_trace] at b
  erw [value_trace, e, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, b, mul_one]

theorem value_physical (s : Partition c) (nn : ∀ i, 0 ≤ c i) (total : ∑ i, c i = 1) :
    Physical c (value s) := by
  have d := trace_law one_pos (operator_compatible s)
  refine ⟨nn, total, d.pos, d.add, value_mul s, value_scalar s total, d.unitary, fun X Y h => ?_⟩
  cases isEmpty_or_nonempty X.D with
  | inl empty =>
    exact (d.empty X).trans_le (eval_nonneg d Y)
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inr ny => exact value_dpi s total h
    | inl empty =>
      obtain ⟨Φ, _⟩ := h
      obtain ⟨x⟩ := nx
      have e := congrArg (fun Z : Sq X.D => Z x x) Φ.trace_preserving
      simp [Matrix.sum_apply, Matrix.mul_apply] at e

def partitionOf (total : ∑ i, c i = 1) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    {a b : PhaseLabel (Option L)} (ha : Steps a) (hb : Steps b)
    (hm : ∀ l, freq a (some l) + freq b (some l) = 2 * t * c l)
    (hz : freq a none + freq b none = 2 * (1 - t)) : Partition c where
  index := ⟨t, ht, hu, freq (joinLabel a b), freq_nn _, freq_total _, by
    intro l
    rw [freq_first, freq_second]
    cases l with
    | none => exact hz
    | some l => rw [hm, enlarged, degreePart, total, div_one, mul_assoc]⟩
  label := joinLabel a b
  finite := join_steps ha hb
  distribution := rfl

theorem pair_physical (nn : ∀ i, 0 ≤ c i) (total : ∑ i, c i = 1)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) {a b : PhaseLabel (Option L)}
    (ha : Steps a) (hb : Steps b)
    (hm : ∀ l, freq a (some l) + freq b (some l) = 2 * t * c l)
    (hz : freq a none + freq b none = 2 * (1 - t)) :
    Physical c (traceValue (directPair a b) (1 / (2 * t))) := by
  let s := partitionOf total ht hu ha hb hm hz
  have eq : value s = traceValue (directPair a b) (1 / (2 * t)) :=
    funext (direct_value_eq s)
  rw [← eq]
  exact value_physical s nn total

end ArcFamily
