import PinTablePower

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

theorem weighted_scalar {A : Type*} [CommSemiring A] [Algebra ℝ≥0 A] (f : A →+* ℝ)
    (hn : ∀ x, 0 ≤ f x) (c : ℝ≥0) (x : A) : f (c • x) = c * f x := by
  rw [Algebra.smul_def,map_mul]
  congr 1
  let g : ℝ≥0 →+* ℝ := f.comp (algebraMap ℝ≥0 A)
  have mono : Monotone g := by
    intro a b h
    obtain ⟨d,rfl⟩ := exists_add_of_le h
    rw [map_add]
    exact le_add_of_nonneg_right (hn _)
  have near (n : ℕ) : |(n:ℝ) * (g c - (c:ℝ))| ≤ 1 := by
    let m := ⌊(n:ℝ≥0) * c⌋₊
    have lo : (m:ℝ≥0) ≤ n * c := Nat.floor_le (by positivity)
    have hi : (n:ℝ≥0) * c < m + 1 := Nat.lt_floor_add_one _
    have low := mono lo
    have high := mono hi.le
    rw [map_natCast,map_mul,map_natCast] at low
    rw [map_mul,map_natCast,map_add,map_natCast,map_one] at high
    have l : (m:ℝ) ≤ (n:ℝ) * c := by exact_mod_cast lo
    have u : (n:ℝ) * c < m + 1 := by exact_mod_cast hi
    rw [abs_le]
    constructor
    · linarith
    · linarith
  change g c = (c:ℝ)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |g c - (c:ℝ)|)
  have le := near n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at le
  exact le.not_gt ((div_lt_iff₀ pos).mp hn)

theorem weighted_pos [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ f : Space w →+* ℝ, (∀ x y, Weighted w x y → f x ≤ f y) →
      ∀ x, x ≠ 0 → 0 < f x := by
  intro inst f h x hx
  let _ := packetAlgebra hw
  have nn (z : Space w) : 0 ≤ f z := (map_zero f).symm.le.trans (h _ _ (weighted_zero hw z))
  obtain ⟨t,u⟩ := (weighted_order hw).lower _ hx
  have p := h _ _ u
  rw [map_one,weighted_scalar f nn] at p
  exact pos_of_mul_pos_right (zero_lt_one.trans_le p) t.coe_nonneg

theorem weighted_flat [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ f : Space w →+* ℝ, (∀ x y, Below w x y → f x ≤ f y) →
      f (shift w 1) = 1 → ∀ x, μ hw x = 1 → f x = 1 := by
  intro inst f h e x hx
  let _ := packetAlgebra hw
  have ord := reset_order hw
  have z : f (shift w 0) = 1 := by rw [ord.zero,map_one]
  have u (n : ℕ) : f (shift w (n:ℝ)) = 1 := by
    induction n with
    | zero => simpa using z
    | succ n ih => rw [Nat.cast_succ,ord.shift,map_mul,ih,e,mul_one]
  have flat (t : ℝ) : f (shift w t) = 1 := by
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    have p := u n
    have q : f (shift w (-(n:ℝ))) = 1 := by
      have a := z
      rw [← neg_add_cancel (n:ℝ),ord.shift,map_mul,p,mul_one] at a
      exact a
    exact le_antisymm ((h _ _ (ord.mono (abs_lt.mp hn).2.le)).trans p.le)
      (q.ge.trans (h _ _ (ord.mono (abs_lt.mp hn).1.le)))
  obtain ⟨X,rfl⟩ := tag_surj w x
  obtain ⟨a,b,r,s⟩ := pinned_box_re hw X hx
  exact le_antisymm ((h _ _ (below_tag.mpr s)).trans (flat b).le)
    ((flat a).ge.trans (h _ _ (below_tag.mpr r)))

end PinnedRates
#print axioms PinnedRates.weighted_scalar
#print axioms PinnedRates.weighted_pos
#print axioms PinnedRates.weighted_flat
