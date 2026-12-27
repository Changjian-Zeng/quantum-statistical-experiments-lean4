import ScaleBlocks

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon RowCompare
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000
variable {L : Type} {X Y : States L}

variable {r : ℝ}

theorem Stable.slope_bound {f : States L → ℝ} (hf : Stable X f)
    {s : ℝ} (q : s ∈ ratios X Y) : s * f Y ≤ 1 := by
  obtain ⟨n,m,hn,b,rfl⟩ := q
  rw [div_mul_eq_mul_div,div_le_one (by exact_mod_cast hn : (0:ℝ) < n)]
  exact hf.block b

theorem Stable.upper {f : States L → ℝ} (hf : Stable X f)
    (h : 1 ≤ r * f Y) : r ∈ upperBounds (ratios X Y) := by
  have a : 0 < f Y := (hf.pos Y).lt_of_ne (by
    intro e
    rw [← e,mul_zero] at h
    exact one_pos.not_ge h)
  intro s q
  exact le_of_mul_le_mul_right ((hf.slope_bound q).trans h) a

variable [Fintype L]

theorem bound_positive (hi : Function.Injective X.val.val.val)
    (hr : r ∈ upperBounds (ratios X Y)) : 0 < r := by
  let : Nonempty Y.val.val.D := Y.val.property
  obtain ⟨n,hn,p⟩ := faithful_preparation (states_valid X) (states_faithful Y)
    (fun i j h => congrArg _ (hi h))
  have h : (1:ℝ) / n ≤ r :=
    hr ⟨n,1,hn,(plain_one_iff _ _ _).mpr p,by rw [Nat.cast_one]⟩
  exact lt_of_lt_of_le (by positivity) h

theorem bound_cancel (hi : Function.Injective X.val.val.val)
    (hr : r ∈ upperBounds (ratios X Y)) {n m : ℕ}
    (h : cancel reaches (mass Y ^ m) (mass X ^ n)) : (m:ℝ) ≤ r*n := by
  obtain ⟨k,hk,e⟩ := catalyst_blocks hi h
  by_contra! lt
  obtain ⟨t,ht⟩ := exists_nat_gt (r*k/((m:ℝ)-r*n))
  have hn : 0 < n*t+k := by omega
  have g := (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < _)).mp
    (hr ⟨_,_,hn,e t,rfl⟩)
  push_cast at g
  linarith [(div_lt_iff₀ (sub_pos.mpr lt)).mp ht]

theorem stable_witness (hi : Function.Injective X.val.val.val)
    (hr : r ∈ upperBounds (ratios X Y)) :
    ∃ f : States L → ℝ, Stable X f ∧ 1 ≤ r * f Y := by
  have p := bound_positive hi hr
  have h : ¬ Breach (cancel reaches) (mass X) (mass Y) (1/r) := by
    rintro ⟨n,m,_,lt,e⟩
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ p,mul_comm] at lt
    exact lt.not_ge (bound_cancel hi hr e)
  obtain ⟨s,g⟩ := scale_separate (reaches_law L) (mass_floor X) (mass_floor Y)
    (mass_cover X hi Y) (one_div_pos.mpr p) h
  exact ⟨_,scale_read hi s,by rw [mul_comm];exact (div_le_iff₀ p).mp g⟩

theorem stable_upper_iff (hi : Function.Injective X.val.val.val) :
    r ∈ upperBounds (ratios X Y) ↔ ∃ f : States L → ℝ, Stable X f ∧ 1 ≤ r * f Y :=
  ⟨stable_witness hi,fun ⟨_,h,q⟩ => h.upper q⟩

theorem stable_threshold (hi : Function.Injective X.val.val.val) :
    AtLeastOne X.val.val.val Y.val.val.val ↔ ∀ f : States L → ℝ, Stable X f → f Y ≤ 1 := by
  constructor
  · intro h f hf
    by_contra! le
    have p := zero_lt_one.trans le
    have b := hf.upper (Y := Y) (r := 1/f Y) (by rw [div_mul_cancel₀ _ p.ne'])
    exact ((div_lt_one p).mpr le).not_ge (h _ b)
  · intro h u hu
    obtain ⟨f,hf,p⟩ := stable_witness (Y := Y) hi hu
    exact p.trans (mul_le_of_le_one_right (bound_positive (Y := Y) hi hu).le (h f hf))

theorem stable_strict (hi : Function.Injective X.val.val.val) :
    StrictGain X.val.val.val Y.val.val.val ↔ ∀ f : States L → ℝ, Stable X f → f Y < 1 := by
  constructor
  · rintro ⟨n,m,hn,hm,b⟩ f hf
    have pm : 0 < m := hn.trans hm
    have q := hf.block (Y := Y) b
    by_contra! h
    have k : (n:ℝ) < m := by exact_mod_cast hm
    exact k.not_ge (le_trans (le_mul_of_one_le_right (by positivity) h) q)
  · intro h
    by_contra g
    have ub : (1:ℝ) ∈ upperBounds (ratios X Y) := by
      rintro v ⟨n,m,hn,b,rfl⟩
      rw [div_le_one (by exact_mod_cast hn : (0:ℝ) < n)]
      exact_mod_cast (le_of_not_gt fun p => g ⟨n,m,hn,p,b⟩ : m ≤ n)
    obtain ⟨f,hf,p⟩ := stable_witness hi ub
    rw [one_mul] at p
    exact (h f hf).not_ge p

end PacketSystems
