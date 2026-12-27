import TableTangent

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

variable {g : States T → ℝ}

theorem direction_nonneg
    (mono : ∀ A B, reaches (mass A) (mass B) → g A ≤ g B)
    (prod : ∀ A B, g (pair A B) = g A + g B)
    (A : States T) : 0 ≤ g A := by
  have k := mono (many A 0) A (by rw [mass_many,pow_zero];exact mass_floor A)
  simpa only [pair_power mono prod,Nat.cast_zero,zero_mul] using k

theorem direction_repeat
    (mono : ∀ A B, reaches (mass A) (mass B) → g A ≤ g B)
    (prod : ∀ A B, g (pair A B) = g A + g B)
    (q : R * g Y ≤ g X) {n m : ℕ} (hm : (m:ℝ) ≤ n * R) :
    g (many Y m) ≤ g (many X n) := by
  rw [pair_power mono prod,pair_power mono prod]
  refine (mul_le_mul_of_nonneg_right hm (direction_nonneg mono prod Y)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n)

theorem direction_of_repeat
    (mono : ∀ A B, reaches (mass A) (mass B) → g A ≤ g B)
    (prod : ∀ A B, g (pair A B) = g A + g B)
    (hr : 0 ≤ R)
    (q : ∀ n m : ℕ, 0 < n → (m:ℝ) ≤ n * R → g (many Y m) ≤ g (many X n)) :
    R * g Y ≤ g X := by
  have hx := direction_nonneg mono prod X
  by_contra! lt
  have hy : 0 < g Y := lt_of_not_ge (fun le =>
    lt.not_ge ((mul_nonpos_of_nonneg_of_nonpos hr le).trans hx))
  obtain ⟨m,n,hn,p,h⟩ := rational_inside (div_nonneg hx hy.le) ((div_lt_iff₀ hy).mpr lt)
  have k := q n m hn h.le
  rw [pair_power mono prod,pair_power mono prod] at k
  rw [← mul_div_assoc,div_lt_iff₀ hy] at p
  exact p.not_ge k

variable [Fintype T]

theorem lower_powers (lo : lowerTables X.val.val Y.val.val R)
    {n m : ℕ} (hm : (m:ℝ) ≤ n * R) :
    lowerTables (many X n).val.val (many Y m).val.val 1 := by
  let : Nonempty X.val.val.D := X.val.property
  let : Nonempty Y.val.val.D := Y.val.property
  let : Nonempty (many X n).val.val.D := (many X n).val.property
  let : Nonempty (many Y m).val.val.D := (many Y m).val.property
  refine OrderFamily.lower_iff.mpr ?_
  intro w F r hw hs
  have le := OrderFamily.lower_comparison lo r hw hs
  have p := direction_repeat (X := X) (Y := Y) (g := fun A => -log (F A.val.val))
    (fun A B e => neg_le_neg (log_le_log (r.pos B.val.val B.val.property)
      (r.mono B.val.val A.val.val e))) (fun A B => by
        change -log (F (A.val.val.prod B.val.val)) = _
        rw [r.mul,log_mul (r.pos _ A.val.property).ne' (r.pos _ B.val.property).ne']
        ring) (by linarith) hm
  simpa only [one_mul] using (neg_le_neg_iff.mp p)

theorem upper_powers [DecidableEq T] {i : T} (up : upperTables i X.val.val Y.val.val R)
    {n m : ℕ} (hm : (m:ℝ) ≤ n * R) :
    upperTables i (many X n).val.val (many Y m).val.val 1 := by
  let : Nonempty X.val.val.D := X.val.property
  let : Nonempty Y.val.val.D := Y.val.property
  let : Nonempty (many X n).val.val.D := (many X n).val.property
  let : Nonempty (many Y m).val.val.D := (many Y m).val.property
  refine OrderFamily.upper_iff.mpr ?_
  intro w F r hb hs hn
  have le := OrderFamily.upper_comparison up r hb hs hn
  rw [one_mul]
  refine direction_repeat (X := X) (Y := Y) (g := fun A => log (F A.val.val))
    (fun A B e => log_le_log (r.pos A.val.val A.val.property)
      (r.mono B.val.val A.val.val e)) (fun A B => ?_) le hm
  change log (F (A.val.val.prod B.val.val)) = _
  rw [r.mul,log_mul (r.pos _ A.val.property).ne' (r.pos _ B.val.property).ne']

end PacketSystems
