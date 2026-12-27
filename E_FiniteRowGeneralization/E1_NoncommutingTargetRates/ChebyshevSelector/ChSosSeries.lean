import ChSosRoot

namespace ChebyshevSelector
open Polynomial Filter Topology
variable {a b : ℝ} {u v z : Polynomial ℝ}

def IntervalSeries (a b : ℝ) (z : ℝ[X]) (d : ℕ) : Prop :=
  ∃ N : ℕ, ∃ (e f : Fin N → ℕ) (p : Fin N → ℝ[X]),
    (∀ i, e i ≤ 1 ∧ f i ≤ 1 ∧ 2*(p i).natDegree + e i + f i ≤ d) ∧
      z = ∑ i, (X - C a)^(e i) * (C b - X)^(f i) * (p i)^2

theorem grow_term (hu : IntervalFactor a b u)
    {e f : ℕ} (he : e ≤ 1) (hf : f ≤ 1) (p : ℝ[X]) :
    ∃ e' f' : ℕ, ∃ q : ℝ[X], e' ≤ 1 ∧ f' ≤ 1 ∧
      2*q.natDegree + e' + f' ≤ u.natDegree + (2*p.natDegree + e + f) ∧
      u * ((X - C a)^e * (C b - X)^f * p^2) =
        (X - C a)^e' * (C b - X)^f' * q^2 := by
  rcases hu with rfl | rfl | ⟨r,rfl⟩
  · rw [natDegree_X_sub_C]
    interval_cases e
    · exact ⟨1,f,p,le_rfl,hf,by omega,by ring⟩
    · have hh : ((X - C a)*p).natDegree ≤ 1 + p.natDegree := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_sub_C]
      exact ⟨0,f,(X - C a)*p,by decide,hf,by omega,by ring⟩
  · rw [degree_right]
    interval_cases f
    · exact ⟨e,1,p,he,le_rfl,by omega,by ring⟩
    · have hh : ((C b - X)*p).natDegree ≤ 1 + p.natDegree := by
        refine natDegree_mul_le.trans ?_
        rw [degree_right]
      exact ⟨e,0,(C b - X)*p,he,by decide,by omega,by ring⟩
  · rw [natDegree_pow,natDegree_X_sub_C]
    have hh : ((X - C r)*p).natDegree ≤ 1 + p.natDegree := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
    exact ⟨e,f,(X - C r)*p,he,hf,by omega,by ring⟩

theorem IntervalSeries.mul {d : ℕ} (hv : IntervalSeries a b v d)
    (hu : IntervalFactor a b u) : IntervalSeries a b (u*v) (u.natDegree + d) := by
  obtain ⟨N,e,f,p,h,rfl⟩ := hv
  choose e' f' q he hf hq hg using
    fun i => grow_term hu (h i).1 (h i).2.1 (p i)
  refine ⟨N,e',f',q,fun i => ⟨he i,hf i,(hq i).trans
    (Nat.add_le_add_left (h i).2.2 _)⟩,?_⟩
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ hg

theorem IntervalSeries.zero (a b : ℝ) (d : ℕ) : IntervalSeries a b 0 d :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩

theorem IntervalSeries.add_const {d : ℕ} (hv : IntervalSeries a b v d)
    {c : ℝ} (hc : 0 ≤ c) : IntervalSeries a b (C c + v) d := by
  obtain ⟨N,e,f,p,h,rfl⟩ := hv
  refine ⟨N+1,Fin.cons 0 e,Fin.cons 0 f,Fin.cons (C (Real.sqrt c)) p,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.cons_succ] using h j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,pow_zero,one_mul,← map_pow,Real.sq_sqrt hc]

theorem IntervalSeries.mono {d k : ℕ} (hv : IntervalSeries a b v d)
    (h : d ≤ k) : IntervalSeries a b v k := by
  obtain ⟨N,e,f,p,hp,hz⟩ := hv
  exact ⟨N,e,f,p,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.trans h⟩,hz⟩

end ChebyshevSelector
