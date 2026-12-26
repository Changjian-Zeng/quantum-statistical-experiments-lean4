import QuantumCommon.OrderScaleWindow
import QuantumCommon.OrderSourceReal
import QuantumCommon.OrderRates

/-! With an interior minimizing order, a fixed nonorthogonal auxiliary
pair cannot repair a failure of critical attainment, even along a subsequence. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {r t : ℝ}

theorem fixed_interior_subsequence
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hxR : x = commonRoot A (tiltRow B t)^r)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hmin : commonProfile A (tiltRow B t) s = commonRoot A (tiltRow B t))
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ fixedBlocks (crossPair x y) (binaryRows A B)
        (binaryRows K L) i ⌊r*i⌋₊) :
    commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t) := by
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonProfile A (tiltRow B t) s := by
    rw [hmin]
    exact (psd_root_nn ha.1 hb').lt_of_ne fun h0 =>
      hx.1.ne' (hxR.trans (by rw [← h0,zero_rpow hr.ne']))
  obtain ⟨c,hc,g⟩ := overlap_window hx hy ha hb hr he hxR hk hl hne
  have hlim : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      c * commonProfile A (tiltRow B t) s ^ j ≤ maximalMass A (tiltRow B t) j := by
    intro N
    obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)/r)
    obtain ⟨i,hi,hf⟩ := h M
    have hi' : 0 ≤ r*i := by positivity
    refine ⟨⌊r*i⌋₊,(Nat.le_floor_iff hi').mpr ?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hr).mp (hM.le.trans (by exact_mod_cast hi))
    · rw [hmin]
      exact g i _ (Nat.floor_le hi') (Nat.lt_floor_add_one _) hf
  have eq := (interior_rigidity ha.1 hb' hs hp hc hlim).2 1
  rw [hmin] at eq
  exact (mass_saturation ha.1 hb' zero_lt_one).mp eq.ge

theorem fixed_interior_rate
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hmin : commonProfile A (tiltRow B t) s = commonRoot A (tiltRow B t))
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0) :
    let R := commonRoot A (tiltRow B t)
    let test := x < R^r ∨ (x = R^r ∧ R ∈ commonTraces A (tiltRow B t))
    let X := crossPair x y
    let Y := binaryRows A B
    (test ↔ EventuallyFloor (plainBlocks X Y) r) ∧
    (test ↔ EventuallyFloor (fixedBlocks X Y (binaryRows K L)) r) := by
  intro R test X Y
  have a : test → EventuallyFloor (plainBlocks X Y) r :=
    real_order_floor hx hy ha hb hr he
  have b : EventuallyFloor (plainBlocks X Y) r →
      EventuallyFloor (fixedBlocks X Y (binaryRows K L)) r := by
    rintro ⟨N,hN⟩
    exact ⟨N,fun i hi => exact_kron (hN i hi) (exact_id (binaryRows K L))⟩
  have g : EventuallyFloor (fixedBlocks X Y (binaryRows K L)) r → test := by
    rintro ⟨N,hN⟩
    have h : EventuallyFloor (overlapBlocks X Y) r :=
      ⟨N,fun i hi => ⟨J,inferInstance,inferInstance,K,L,hk,hl,hne,hN i hi⟩⟩
    rcases (real_floor_necessary hx hy ha hb hr he (overlap_tests hx hy ha hb) h).lt_or_eq
      with hlt|eq
    · exact Or.inl hlt
    exact Or.inr ⟨eq,fixed_interior_subsequence hx hy ha hb hr he eq hs hmin hk hl hne
      (fun M => ⟨max M N,le_max_left _ _,hN _ (le_max_right _ _)⟩)⟩
  exact ⟨⟨a,fun h => g (b h)⟩,⟨fun h => b (a h),g⟩⟩

end QuantumCommon
