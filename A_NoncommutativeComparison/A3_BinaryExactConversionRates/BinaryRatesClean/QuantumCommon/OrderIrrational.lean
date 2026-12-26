import QuantumCommon.OrderCycleGrid
import QuantumCommon.OrderInteriorRate
import QuantumCommon.WalkCritical
import Mathlib.NumberTheory.Real.Irrational

/-! At irrational slopes the floor never hits the line. A fixed
auxiliary experiment and a length-dependent one need not have the
same attainable rates, even for commuting qubit outputs. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {r t : ℝ}

theorem irrational_grid (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (hir : Irrational r) (he : log (x/y) = r*t) :
    (x ≤ commonRoot A (tiltRow B t)^r ↔
      EventuallyFloor (overlapBlocks (crossPair x y) (binaryRows A B)) r) ∧
    (x ≤ commonRoot A (tiltRow B t)^r ↔
      ∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i →
        overlapBlocks (crossPair x y) (binaryRows A B) i j) := by
  have g (i j : ℕ) (hi : 0 < i) (eq : (j:ℝ) = r*i) : False := by
    have e : r = (j:ℝ)/i := (eq_div_iff (by exact_mod_cast hi.ne' : (i:ℝ) ≠ 0)).mpr eq.symm
    exact hir.ne_rational (j:ℤ) (i:ℤ) (by simpa using e)
  have ht := overlap_real_lattice hx hy ha hb hr he
  have iff' : x ≤ commonRoot A (tiltRow B t)^r ↔
      x ≤ commonRoot A (tiltRow B t)^r ∧ (x = commonRoot A (tiltRow B t)^r →
        ∀ i j : ℕ, 0 < i → (j:ℝ) = r*i →
          commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t)) :=
    ⟨fun h => ⟨h,fun _ i j hi eq => False.elim (g i j hi eq)⟩,And.left⟩
  exact ⟨iff'.trans ht.1,iff'.trans ht.2⟩

theorem critical_root_missing :
    commonRoot criticalA criticalB ∉ commonTraces criticalA criticalB := by
  intro h
  have h' := (mass_saturation criticalA_state.1 criticalB_state.1 zero_lt_one).mpr h
  have hx : (4/5:ℝ) ∈ Set.Ioc 0 1 := by constructor <;> norm_num
  apply critical_no_exact zero_lt_one
  apply ordinary_shared
  apply (cross_to_mass hx hx criticalA_state criticalB_state (t:=0)
    (n:=1) (m:=1) (by norm_num)).mpr
  rw [critical_root] at h'
  simpa only [tiltRow,exp_zero,Complex.ofReal_one,one_smul] using h'

theorem irrational_phase (hr : 0 < r) (hir : Irrational r) :
    let p := (4/5:ℝ)^r
    let X := crossPair p p
    let Y := binaryRows criticalA criticalB
    (∀ i j : ℕ, 0 < i → (j:ℝ) ≤ r*i → overlapBlocks X Y i j) ∧
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K L : Sq κ),
      IsQuantumState K → IsQuantumState L → K*L ≠ 0 →
        ∀ᶠ i : ℕ in atTop, ¬ fixedBlocks X Y (binaryRows K L) i ⌊r*i⌋₊) := by
  intro p X Y
  have hp : p ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) r,Real.rpow_lt_one (by norm_num) (by norm_num) hr⟩
  have hp' : p ∈ Set.Ioc (0:ℝ) 1 := ⟨hp.1,hp.2.le⟩
  have he : log (p/p) = r*0 := by rw [div_self hp.1.ne',log_one,mul_zero]
  have hb : tiltRow criticalB 0 = criticalB := by simp [tiltRow]
  have hpr : p = commonRoot criticalA (tiltRow criticalB 0)^r := by
    rw [hb,critical_root]
  refine ⟨(irrational_grid hp hp criticalA_state criticalB_state hr hir he).2.mp hpr.le,?_⟩
  intro κ f d K L hk hl hn
  have hmin : commonProfile criticalA (tiltRow criticalB 0) (1/2) =
      commonRoot criticalA (tiltRow criticalB 0) := by rw [hb,critical_half,critical_root]
  rw [eventually_atTop]
  by_contra! h
  have ha := fixed_interior_subsequence hp' hp' criticalA_state criticalB_state hr he hpr
    (s:=1/2) (by constructor <;> norm_num) hmin hk hl hn h
  rw [hb] at ha
  exact critical_root_missing ha

theorem sqrt_two_phase :
    let p := (4/5:ℝ)^√2
    let X := crossPair p p
    let Y := binaryRows criticalA criticalB
    (∀ i j : ℕ, 0 < i → (j:ℝ) ≤ √2*i → overlapBlocks X Y i j) ∧
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K L : Sq κ),
      IsQuantumState K → IsQuantumState L → K*L ≠ 0 →
        ∀ᶠ i : ℕ in atTop, ¬ fixedBlocks X Y (binaryRows K L) i ⌊√2*i⌋₊) :=
  irrational_phase (by positivity) irrational_sqrt_two

end QuantumCommon
