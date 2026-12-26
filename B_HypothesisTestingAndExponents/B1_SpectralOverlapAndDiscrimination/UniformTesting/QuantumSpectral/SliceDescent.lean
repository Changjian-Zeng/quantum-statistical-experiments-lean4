import QuantumSpectral.SliceRootRates
import QuantumSpectral.SliceFrequentPoly
import QuantumSpectral.HomogeneousScale
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem extend_degree {M b : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (top : ∀ Z ∈ S ∪ R, ‖Z.trace‖ ≤ M)
    (h : Decomposes S R n b) (k : ℕ) :
    Decomposes S R (n+k) (b*M^k) := by
  obtain ⟨f,hf,l,r⟩ := h
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have hk : Homogeneous k (fun Z : Space m => Z.trace^k) := by
    apply (homogeneous_scale_iff _ _).mpr
    refine ⟨?_,fun z Z => ?_⟩
    · induction k with
      | zero => simpa using (Poly.const (m:=m) 1)
      | succ k ih => simpa only [pow_succ] using ih.mul tr
    · rw [trace_smul,smul_eq_mul,mul_pow]
  refine ⟨_,hf.mul hk,?_,?_⟩
  · intro Z hz
    rw [norm_mul,norm_pow]
    exact mul_le_mul (l Z hz) (pow_le_pow_left₀ (norm_nonneg _) (top Z (.inl hz)) _)
      (by positivity) hb
  · intro Z hz
    rw [pow_add,← sub_mul,norm_mul,norm_pow]
    exact mul_le_mul (r Z hz) (pow_le_pow_left₀ (norm_nonneg _) (top Z (.inr hz)) _)
      (by positivity) hb

theorem coverage_ratio {M q v : ℝ} (hm : 0 < M) (hq : 0 < q) (hv : q < v) :
    ∃ H : ℕ, 0 < H ∧ ∀ n k : ℕ, H*k ≤ n → q^n*M^k ≤ v^(n+k) := by
  have hp := hq.trans hv
  have ha : 1 < v/q := (one_lt_div hq).mpr hv
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (M/v) ha
  refine ⟨h+1,Nat.succ_pos _,fun n k b => ?_⟩
  have le := (pow_le_pow_left₀ (by positivity) hh.le k).trans
    (show ((v/q)^h)^k ≤ (v/q)^n by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ha.le (by nlinarith))
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at le
  rwa [pow_add,mul_comm (q^n)]

def RecentGood (S R : Set (Space m)) (q : ℝ) (H N : ℕ) : Prop :=
  ∃ n k : ℕ, N=n+k ∧ H*k ≤ n ∧ Decomposes S R n (q^n)

theorem promote_recent {M q v : ℝ} (hm : 0 < M) (hq : 0 < q) (hv : q < v)
    (top : ∀ Z ∈ S ∪ R, ‖Z.trace‖ ≤ M) :
    ∃ H : ℕ, 0 < H ∧ ∀ N, RecentGood S R q H N → Decomposes S R N (v^N) := by
  obtain ⟨H,hh,g⟩ := coverage_ratio hm hq hv
  refine ⟨H,hh,?_⟩
  rintro _ ⟨n,k,rfl,b,d⟩
  obtain ⟨f,hf,l,r⟩ := extend_degree (pow_pos hq n).le top d k
  exact ⟨f,hf,fun z hz => (l z hz).trans (g n k b),fun z hz => (r z hz).trans (g n k b)⟩

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy


theorem recent_iff_direct (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ H : ℕ, 0 < H → ∀ᶠ N : ℕ in atTop,
        RecentGood (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) q H N := by
  rw [eventual_poly_psd kx ky hx hy]
  constructor
  · rintro ⟨q,hq,u,h⟩
    exact ⟨q,hq,u,fun _ _ => h.mono fun N g => ⟨N,0,rfl,by simp,g⟩⟩
  rintro ⟨q,hq,u,h⟩
  obtain ⟨v,hv,h1⟩ := exists_between u
  obtain ⟨M,hm,top⟩ := slice_trace_bound (root_compact_psd d kx (forall_mem_range.mpr hx))
    (root_compact_psd r ky (forall_mem_range.mpr hy))
  obtain ⟨H,hH,g⟩ := promote_recent hm hq hv top
  exact ⟨v,hq.trans hv,h1,(h H hH).mono g⟩

theorem strict_separation_iff_gaps (d r : ℝ) :
    let A := leftDomain (rootAt d '' range X)
    let B := rightDomain (rootAt r '' range Y)
    ((d:EReal) < compactRate X Y true r ∧ compactRate X Y false r ≤ (d:EReal)) ↔
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n : ℕ in atTop, Decomposes A B n (q^n)) ∧
      ∀ q : ℝ, 0 < q → q < 1 → ∃ H : ℕ, 0 < H ∧
        ∃ᶠ N : ℕ in atTop, ∀ n k : ℕ, N=n+k → H*k ≤ n → ¬ Decomposes A B n (q^n) := by
  dsimp only
  rw [frequent_poly_psd kx ky hx hy,← not_lt, recent_iff_direct kx ky hx hy]
  apply and_congr_right
  intro _
  simp only [not_exists,not_and,not_forall,exists_prop,not_eventually,RecentGood]

theorem rates_iff_exact_promotion (r : ℝ) :
    compactRate X Y true r = compactRate X Y false r ↔
      ∀ d : ℝ, (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n : ℕ in atTop,
        Decomposes (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) n (q^n)) →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ExactSlice (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y)) t := by
  rw [rates_agree_iff_promote_psd kx ky hx hy]
  exact forall_congr' fun d => imp_congr_right fun _ =>
    (eventual_poly_psd kx ky hx hy d r).symm.trans (direct_exact_psd kx ky hx hy d r)

end QuantumSpectral

#print axioms QuantumSpectral.extend_degree
#print axioms QuantumSpectral.coverage_ratio
#print axioms QuantumSpectral.RecentGood
#print axioms QuantumSpectral.promote_recent
#print axioms QuantumSpectral.recent_iff_direct
#print axioms QuantumSpectral.strict_separation_iff_gaps
#print axioms QuantumSpectral.rates_iff_exact_promotion
