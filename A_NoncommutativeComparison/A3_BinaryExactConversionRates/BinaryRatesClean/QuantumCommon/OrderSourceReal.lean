import QuantumCommon.OrderSourceRealBase
import QuantumCommon.Operational

/-! A strict comparison allows all sufficiently large output lengths
under a real slope. In the attained equality case no lower cutoff is needed. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y t r : ℝ}

theorem real_strict_lattice (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hlt : x < commonRoot A (tiltRow B t)^r) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, (j:ℝ) ≤ r*i →
      plainBlocks (crossPair x y) (binaryRows A B) i j := by
  let z := x ^ (1/r)
  have hz : 0 < z := Real.rpow_pos_of_pos hx.1 _
  have heq : x = z^r := by
    unfold z
    rw [← Real.rpow_mul hx.1.le,one_div,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  have hb' := tiltRow_psd hb.1 t
  have hp : z < commonRoot A (tiltRow B t) := by
    by_contra! h
    exact hlt.not_ge ((Real.rpow_le_rpow (psd_root_nn ha.1 hb') h hr.le).trans_eq heq.symm)
  have hg := strict_mass_eventually hz ha.1 hb' (show 0 < (1:ℕ) by decide)
    (show z^1 < commonRoot A (tiltRow B t)^1 by simpa using hp)
  filter_upwards [hg] with j hj
  rw [Nat.mul_one] at hj
  exact fun i hij => real_mass_lattice hx hy ha hb hz he heq hij hj.le

theorem real_order_floor (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t)
    (test : x < commonRoot A (tiltRow B t)^r ∨
      (x = commonRoot A (tiltRow B t)^r ∧
        commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t))) :
    EventuallyFloor (plainBlocks (crossPair x y) (binaryRows A B)) r := by
  have hf (i : ℕ) : (⌊r*i⌋₊:ℝ) ≤ r*i := Nat.floor_le (by positivity)
  rcases test with h|⟨heq,hmem⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (real_strict_lattice hx hy ha hb hr he h)
    obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)/r)
    refine ⟨M,fun i hi => hN _ ?_ i (hf i)⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ r*i)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hM.le.trans (by exact_mod_cast hi))
  · exact ⟨0,fun i _ => real_critical_lattice hx hy ha hb hr he heq hmem (hf i)⟩

end QuantumCommon
