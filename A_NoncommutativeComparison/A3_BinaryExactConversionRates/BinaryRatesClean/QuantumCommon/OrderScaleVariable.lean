import QuantumCommon.OrderScaleUniform
import QuantumCommon.InteriorTight
import QuantumCommon.RootAttained

/-! Nonattainment at an interior minimizing order rules out even an
arbitrarily varying auxiliary dimension with a fixed positive lower
bound on the first auxiliary spectrum, restricted to its support. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y t r s d : ℝ}

theorem interior_floor_drop (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hr : 0 < r) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hp : 0 < commonRoot A B)
    (hmin : commonProfile A B s = commonRoot A B)
    (hbad : commonRoot A B ∉ commonTraces A B) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      maximalMass A B ⌊r*i⌋₊ < c * commonRoot A B ^ ⌊r*i⌋₊ := by
  by_contra! h
  have hu : 0 < commonProfile A B s := by rwa [hmin]
  have hlim : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      c * commonProfile A B s ^ j ≤ maximalMass A B j := by
    intro N
    obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)/r)
    obtain ⟨i,hi,hf⟩ := h M
    refine ⟨⌊r*i⌋₊,(Nat.le_floor_iff (by positivity : (0:ℝ) ≤ r*i)).mpr ?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hr).mp (hM.le.trans (by exact_mod_cast hi))
    · rwa [hmin]
  have eq := (interior_rigidity ha hb hs hu hc hlim).2 1
  rw [hmin] at eq
  exact hbad ((mass_saturation ha hb zero_lt_one).mp eq.ge)

theorem variable_interior_exclusion
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hxR : x = commonRoot A (tiltRow B t)^r)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hmin : commonProfile A (tiltRow B t) s = commonRoot A (tiltRow B t))
    (hbad : commonRoot A (tiltRow B t) ∉ commonTraces A (tiltRow B t))
    (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {K L E : Sq κ},
      IsQuantumState K → IsQuantumState L → K*L ≠ 0 → E.PosSemidef → E*E=E →
      E*K=K → (K - (d:ℂ) • E).PosSemidef →
      ¬ fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) i ⌊r*i⌋₊ := by
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonRoot A (tiltRow B t) :=
    (psd_root_nn ha.1 hb').lt_of_ne fun h₀ =>
      hx.1.ne' (hxR.trans (by rw [← h₀,zero_rpow hr.ne']))
  obtain ⟨c,hc,g⟩ := overlap_window_uniform hx hy ha hb hr he hxR hd hd1
  obtain ⟨N,hN⟩ := interior_floor_drop ha.1 hb' hr hs hp hmin hbad hc
  refine ⟨N,?_⟩
  intro i hi κ f g' K L E hk hl hne hE hee hek hkd H
  exact (hN i hi).not_ge (g hk hl hne hE hee hek hkd i _ (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one _) H)

end QuantumCommon
