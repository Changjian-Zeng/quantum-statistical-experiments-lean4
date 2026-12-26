import QuantumCommon.MinProfile
import QuantumCommon.TailCost
import QuantumCommon.Period

/-! Classification of eventual equal-length spectra, keeping a single fixed
catalyst throughout. No joining operation on dimension-bounded catalysts. -/

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g N h d c : ℕ} {X Y : Experiment 2 d}

theorem period_exists (hs : ∃ a ∈ S, 0 < a) : ∃ g N, LengthPeriod S g N := by
  obtain ⟨a, ha, hp⟩ := hs
  obtain ⟨g,N,hg,hd,hf⟩ := submonoid_period S ⟨a,hp,ha⟩
  exact ⟨g,N,hg,hd,hf⟩

theorem LengthPeriod.of_eventual_dvd (p : LengthPeriod S g N) {M : ℕ}
    (hd : ∀ n, M ≤ n → n ∈ S → h ∣ n) : h ∣ g := by
  let t := N + M
  have ht : t ≤ g*t := Nat.le_mul_of_pos_left _ p.pos
  have eq : g ∣ g*t := dvd_mul_right _ _
  have u := hd (g*t) (by unfold t at *; omega) (p.full _ (by unfold t at *; omega) eq)
  exact (Nat.dvd_add_right u).mp (hd (g*t+g) (by unfold t at *; omega)
    (p.full _ (by unfold t at *; omega) (dvd_add eq (dvd_refl _))))

def equalHits (r : Realizes S X Y) (K : Experiment 2 c) : AddSubmonoid ℕ where
  carrier := {n | fixedBlocks X Y K n n}
  zero_mem' := (fixed_stable X Y K (fun i => (r.hx i).2) (fun i => (r.hy i).2)).empty 0
  add_mem' := (fixed_stable X Y K (fun i => (r.hx i).2) (fun i => (r.hy i).2)).add

theorem Realizes.subset_hits (r : Realizes S X Y) (K : Experiment 2 c) :
    S ≤ equalHits r K := by
  intro n hn
  by_cases hn' : n = 0
  · subst n
    exact (equalHits r K).zero_mem
  exact exact_kron ((r.plain n n (Nat.pos_of_ne_zero hn')).mpr (.inr ⟨rfl,hn⟩)) (exact_id K)

/-- Every fixed admissible catalyst has a period h dividing g. Its dimension
is at least the index g/h, even if the catalyst is singular. -/
theorem Realizes.period_lower (r : Realizes S X Y) (p : LengthPeriod S g N)
    {K : Experiment 2 c} (hk : PairwiseAux K) :
    ∃ h M, LengthPeriod (equalHits r K) h M ∧ h ∣ g ∧ g / h ≤ c := by
  obtain ⟨a,ha,hp⟩ := p.nontrivial
  obtain ⟨h,M,q⟩ := period_exists (S := equalHits r K) ⟨a,r.subset_hits K ha,hp⟩
  have hd : h ∣ g := p.of_eventual_dvd (M := 0) fun n _ hn =>
    q.divides _ (r.subset_hits K hn)
  refine ⟨h,M,q,hd,?_⟩
  have ht := Nat.le_mul_of_pos_left (N+M) p.pos
  rw [← p.multiple_cost hd (N+M) (by omega)]
  exact r.lower _ (by have := q.pos; omega) K hk
    (q.full _ (by omega) (dvd_add (dvd_refl h) (dvd_mul_of_dvd_left hd _)))

/-- One optimal commuting catalyst at h+gN reaches every large multiple of h.
Reduce the quotient modulo g before filling the remainder for free. -/
theorem Realizes.progression (r : Realizes S X Y) (p : LengthPeriod S g N)
    (hd : h ∣ g) :
    ∃ K : Experiment 2 (g/h), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n : ℕ, (h+g*N)*g+N ≤ n → h ∣ n → fixedBlocks X Y K n n := by
  have hh := Nat.pos_of_dvd_of_pos hd p.pos
  let k := h+g*N
  have hk : N ≤ k := (Nat.le_mul_of_pos_left _ p.pos).trans (Nat.le_add_left _ _)
  rw [← p.multiple_cost hd N hk]
  suffices H : ∃ K : Experiment 2 (minCatDim S k), FaithfulAux K ∧
      K 0 * K 1 = K 1 * K 0 ∧ ∀ n : ℕ, (k*g+N ≤ n ∧ h ∣ n) → fixedBlocks X Y K n n by
    obtain ⟨K,hK,hc,hf⟩ := H
    exact ⟨K,hK,hc,fun n hn hd' => hf n ⟨hn,hd'⟩⟩
  apply r.family_witness k (by unfold k; omega) (fun n => k*g+N ≤ n ∧ h ∣ n)
  rintro n ⟨hn,x,rfl⟩
  let t := x % g
  have ht : k*t ≤ k*g := Nat.mul_le_mul_left k (Nat.mod_lt x p.pos).le
  refine ⟨t, h*x - k*t, p.full _ (by omega) ?_, by omega⟩
  have hu : g ∣ h*x-h*t := by
    rw [← Nat.mul_sub]
    exact dvd_mul_of_dvd_right (by
      refine ⟨x / g, ?_⟩
      have hx := Nat.mod_add_div x g
      unfold t
      omega) _
  unfold k
  rw [Nat.add_mul, ← Nat.sub_sub]
  exact Nat.dvd_sub hu (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)


/-- Exact spectrum: with the optimal dimension no additional smaller
period (and hence no extra sporadic nonmultiples) can occur. -/
theorem Realizes.exact_progression (r : Realizes S X Y) (p : LengthPeriod S g N)
    (hd : h ∣ g) :
    ∃ K : Experiment 2 (g/h), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      LengthPeriod (equalHits r K) h ((h+g*N)*g+N) := by
  obtain ⟨K,hk,hc,hf⟩ := r.progression p hd
  obtain ⟨l,M,q,hl,hcost⟩ := r.period_lower p (faithful_aux_pairwise hk)
  have hh := Nat.pos_of_dvd_of_pos hd p.pos
  have sub : l ∣ h := by
    let t := (h+g*N)*g+N
    have ht := Nat.le_mul_of_pos_left t hh
    have u := q.divides (h*t) (hf _ ht (dvd_mul_right _ _))
    exact (Nat.dvd_add_right u).mp (q.divides (h*t+h)
      (hf _ (ht.trans (Nat.le_add_right _ _)) (dvd_add (dvd_mul_right _ _) (dvd_refl _))))
  have eq : h = l := by
    apply le_antisymm _ (Nat.le_of_dvd hh sub)
    apply Nat.le_of_mul_le_mul_left _ (Nat.div_pos (Nat.le_of_dvd p.pos hd) hh : 0 < g / h)
    rw [Nat.div_mul_cancel hd]
    exact (Nat.div_mul_cancel hl).symm.le.trans (Nat.mul_le_mul_right _ hcost)
  subst l
  exact ⟨K,hk,hc,hh,q.divides,hf⟩

end QuantumCommon
