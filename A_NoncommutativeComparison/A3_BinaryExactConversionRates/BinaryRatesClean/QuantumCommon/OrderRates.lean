import QuantumCommon.OrderTight
import QuantumCommon.OrderScaleFloor
import QuantumCommon.OrderSourceFloor
import QuantumCommon.OrderSourceTest
import QuantumCommon.CrossSpectrum

/-! Exact rational rates, as opposed to the open interval of rates.
A separate nonorthogonal auxiliary experiment is allowed at every length. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {t r : ℝ} {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

theorem overlap_floor_of_plain (h : EventuallyFloor (plainBlocks X Y) r) :
    EventuallyFloor (overlapBlocks X Y) r := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun i hi => overlap_contains_shared (ordinary_shared (h i hi))⟩

theorem overlap_tests (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (i j : ℕ) (_ : 0 < i) (_ : 0 < j)
    (h : overlapBlocks (crossPair x y) (binaryRows A B) i j) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ i ≤ commonProfile A B s ^ j := by
  have h₁ : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have h₂ : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  intro s hs
  have h' := overlap_profile_order_all (crossLeft_state h₁) (crossRight_state h₂) ha hb h s hs
  rwa [cross_profile h₁ h₂ hs] at h'

theorem overlap_rational_rate (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hn : 0 < n) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) :
    let R := commonRoot A (tiltRow B t)
    let test := x^n < R^m ∨ (x^n = R^m ∧ R ∈ commonTraces A (tiltRow B t))
    let F := plainBlocks (crossPair x y) (binaryRows A B)
    let G := overlapBlocks (crossPair x y) (binaryRows A B)
    (test ↔ ∃ k : ℕ, 0 < k ∧ G (k*n) (k*m)) ∧
    (test ↔ ∀ᶠ k : ℕ in atTop, F (k*n) (k*m)) ∧
    (test ↔ EventuallyFloor F ((m:ℝ)/n)) ∧
    (test ↔ EventuallyFloor G ((m:ℝ)/n)) := by
  intro R test F G
  obtain ⟨e,f⟩ := overlap_ray hx hy ha hb hm he
  have g : test → EventuallyFloor F ((m:ℝ)/n) := by
    rintro (hlt|⟨eq,hw⟩)
    · exact strict_order_floor hx hy ha hb hn hm he hlt
    exact critical_floor hx hy ha hb hn hm he eq hw
  have h : EventuallyFloor G ((m:ℝ)/n) → test :=
    fun hf => e.mpr (eventual_floor_ray hn hf)
  exact ⟨e,f,⟨g,fun hf => h (overlap_floor_of_plain hf)⟩,
    ⟨fun hh => overlap_floor_of_plain (g hh),h⟩⟩

theorem overlap_open_rate (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) :
    (∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ≤ commonProfile A B s ^ r) ↔
    ∀ a : ℝ, 0 ≤ a → a < r →
      EventuallyFloor (overlapBlocks (crossPair x y) (binaryRows A B)) a := by
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hy' : y ∈ Set.Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
  constructor
  · intro h a ha' ha''
    exact overlap_floor_of_plain ((cross_spectrum hx hy ha hb r hr.le).1.mp h a ha' ha'')
  · intro h
    exact (real_test_le hx' hy' ha hb hr he).mp
      (real_open_necessary hx' hy' ha hb hr he (overlap_tests hx' hy' ha hb) h)

end QuantumCommon
