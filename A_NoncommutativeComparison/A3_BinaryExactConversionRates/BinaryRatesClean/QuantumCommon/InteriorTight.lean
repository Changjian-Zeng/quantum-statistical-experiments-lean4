import QuantumCommon.InteriorBase
import QuantumCommon.EdgeSpread

/-! A dichotomy on the full interior spectrum, and cancellation of
an exactly returned auxiliary experiment at a tight interior order.
Neither target state is required to be faithful or to commute. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {x y s : ℝ} {n m : ℕ}

theorem interior_rigidity (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 < commonProfile A B s)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * commonProfile A B s ^ n ≤ maximalMass A B n) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, commonProfile A B r = commonProfile A B s) ∧
    (∀ n, maximalMass A B n = commonProfile A B s ^ n) :=
  interior_comparison ha hb hs he (fun w d hw hsum _ hc' hl' =>
    spread_rigid w d _ hw hsum (spread_initial_bound w d hs)
      (spread_tail w d hs) (spread_succ w d s) hc' hl') hc hl

theorem interior_dichotomy (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 < commonProfile A B s) :
    (∀ n, maximalMass A B n = commonProfile A B s ^ n) ∨
      Tendsto (fun n => maximalMass A B n / commonProfile A B s ^ n)
        atTop (nhds 0) := by
  by_cases h : ∀ n, maximalMass A B n = commonProfile A B s ^ n
  · exact Or.inl h
  right
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn : ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε * commonProfile A B s ^ n ≤ maximalMass A B n :=
    fun hh => h (interior_rigidity ha hb hs he hε hh).2
  push Not at hn
  obtain ⟨N,hN⟩ := hn
  filter_upwards [eventually_ge_atTop N] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (psd_mass_nn ha hb n) (pow_pos he n).le)]
  exact (div_lt_iff₀ (pow_pos he n)).mpr (hN n h)

theorem tight_profile_mass (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) {t : ℝ} (he : (n:ℝ)*log (x/y) = m*t)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, commonProfile A (tiltRow B t) r = commonProfile A (tiltRow B t) s) ∧
    (∀ k, maximalMass A (tiltRow B t) k = commonProfile A (tiltRow B t) s ^ k) := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hx' := edge_match hx.1 hy.1 ha.1 hb.1 hs' he ht
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonProfile A (tiltRow B t) s := by
    rcases (profile_nn ha.1 hb' s hs').eq_or_lt with h₀|h₀
    · have hxp := pow_pos hx.1 n
      rw [hx',← h₀,zero_pow hm.ne'] at hxp
      exact False.elim (lt_irrefl _ hxp)
    · exact h₀
  obtain ⟨c,hc,hL⟩ := shared_ray_all hx hy ha hb he h
  apply interior_rigidity ha.1 hb' hs hp hc
  intro N
  refine ⟨m*N,Nat.le_mul_of_pos_left N hm,?_⟩
  have g := hL N
  rwa [hx',← pow_mul] at g

theorem tight_quantum_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m) :
    sharedBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨fun h => ?_,fun h => ordinary_shared h⟩
  let t := (n:ℝ)*log (x/y)/m
  have he : (n:ℝ)*log (x/y) = m*t :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).symm
  apply (cross_to_mass hx hy ha hb he).mpr
  rw [(tight_profile_mass hx hy ha hb hm hs he ht h).2 m]
  exact (edge_match hx.1 hy.1 ha.1 hb.1 ⟨hs.1.le,hs.2.le⟩ he ht).le

end QuantumCommon
