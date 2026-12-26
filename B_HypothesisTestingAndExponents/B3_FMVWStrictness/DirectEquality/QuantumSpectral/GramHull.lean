import QuantumSpectral.OrbitTest
import QuantumSpectral.CircularHull
import QuantumSpectral.PositiveExact
import QuantumSpectral.AbsorbPowers

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)} {n : ℕ} {X : Space m}

theorem degree_limit {b a : ℝ} (hb : 0 ≤ b) (m n : ℕ)
    (h : ∀ k : ℕ, a^k ≤ (Nat.multichoose (m^2) (n*k) : ℝ) * b^k) : a ≤ b := by
  by_contra! ba
  obtain ⟨u,bu,ua⟩ := exists_between ba
  obtain ⟨v,uv,va⟩ := exists_between ua
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventual_power_le (hb.trans_lt bu) uv (m^2) (((n:ℝ)+1)^(m^2)))).exists
  apply (pow_lt_pow_left₀ va (hb.trans (bu.le.trans uv.le)) hk.ne').not_ge
  apply (h k).trans
  apply le_trans _ he
  refine mul_le_mul ?_ (pow_le_pow_left₀ hb bu.le k) (pow_nonneg hb k) (by positivity)
  rw [← mul_pow]
  have bnd : (Nat.multichoose (m^2) (n*k) : ℝ) ≤ ((n:ℝ)*k+1)^(m^2) := by
    exact_mod_cast multichoose_bound m (n*k)
  exact bnd.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)

theorem gram_circular (Z : Space m) (h : Z ∈ gramSet S) (c : ℂ) (hc : ‖c‖ = 1) :
    c • Z ∈ gramSet S := by
  obtain ⟨A,ha,e⟩ := h
  refine ⟨A,ha,?_⟩
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm c,Complex.star_def,Complex.conj_mul',hc]
  simpa using e

theorem gram_hull (ne : S.Nonempty) (cs : IsCompact S) (ps : ∀ A ∈ S, A.PosSemidef) :
    X ∈ hull (gramSet S) ↔ TrialMax (fun A : ↥S => A.val) (X*Xᴴ) := by
  let K := ↥S
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp cs
  let _ : Nonempty K := ne.to_subtype
  have ha : ∀ Y : K, Y.val.PosSemidef := fun Y => ps Y Y.property
  have ns : (gramSet S).Nonempty := by
    obtain ⟨A,hA⟩ := ne
    exact ⟨0,A,hA,by simpa using (ps A hA).nonneg⟩
  constructor
  · intro h n f hf
    obtain ⟨Z,_,maxZ⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := K))
      (hf.continuous continuous_subtype_val ha).continuousOn
    obtain ⟨p,hp,e,b⟩ := trial_dual hf X
    refine ⟨Z,?_⟩
    have u : ‖p X‖ ≤ Real.sqrt (f Z.val) := by
      apply h p hp.poly
      rintro Y ⟨A,hA,hY⟩
      exact Real.le_sqrt_of_sq_le ((b Y).trans ((hf.order (posSemidef_self_mul_conjTranspose Y)
        (ps A hA) hY).trans (maxZ (mem_univ (⟨A,hA⟩ : K)))))
    exact e.symm.le.trans ((pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq
      (Real.sq_sqrt (hf.nonneg (ha Z))))
  · intro h
    apply circular_hull ns gram_circular
    intro n p hp b hb
    obtain ⟨Z,hZ⟩ := ns
    have b0 := (norm_nonneg _).trans (hb Z hZ)
    suffices ‖p X‖^2 ≤ b^2 by nlinarith
    apply degree_limit (sq_nonneg _) m n
    intro k
    obtain ⟨f,hf,lo,up⟩ := orbit_test (hp.pow k)
    obtain ⟨Y,hY⟩ := h _ f hf
    have r := lo X
    simp only [norm_pow,← pow_mul, Nat.mul_comm k 2] at r
    rw [← pow_mul]
    apply r.trans
    apply mul_le_mul_of_nonneg_left (hY.trans _) (by positivity)
    apply up _ (ha Y)
    intro A e
    rw [norm_pow,← pow_mul,Nat.mul_comm k 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _)
      (hb A ⟨Y,Y.property,e.le⟩) 2) _

theorem Positive.gram_rate {Y : Space m} (hx : X ∈ flatStates m)
    (ht : Positive.PositiveFamily T) (r a : ℝ) (he : Y*Yᴴ = Real.exp a • X) :
    Y ∈ hull (gramSet (augmentedTests T r)) ↔ a ≤ strongRate {X} T r := by
  rw [gram_hull ⟨X,Or.inl hx⟩ (Positive.augmented_compact hx ht r)
    (fun A h => Positive.augmented_pos ht r ⟨A,h⟩),he]
  exact (Positive.strong_power hx ht r a).1.symm

end QuantumSpectral
