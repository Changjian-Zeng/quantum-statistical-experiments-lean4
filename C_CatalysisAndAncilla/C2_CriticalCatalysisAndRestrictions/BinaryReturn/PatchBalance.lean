import PatchMotion

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {A : Chart J O}

def Equilibrium (f : ℝ → ℝ) (m : J → ℕ) (A : Chart J O) :=
  (∀ i, 0 < m i → frozen f (m i) (A.up i) (A.down i) 0 = 0 ∧
      frozen f (m i) (A.up i) (A.down i) 1 = 0) ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    (∑ i, ∑ r ∈ Finset.range (m i),
      exp ((r:ℝ)*f t) * frozen f (m i) (A.up i) (A.down i) t) = 0

omit [DecidableEq O] in
theorem cross_eq (P Q : ℝ → Matrix O O ℂ) (n j m r : ℕ) :
    (if r ≤ j then drift n m (weight f n) (fun i => P (parameter n i))
      (fun i => Q (parameter n i)) (j-r) else 0).re / weight f n j =
      crossFlow f m r P Q n j := by
  by_cases a : r ≤ j
  · by_cases b : j-r+m ≤ n
    · simp only [crossFlow,drift,a,b,ite_true,and_self,localFlow,Complex.sub_re,
        Complex.re_ofReal_mul,← weight_prev _ _ _ _ a,← weight_next]
      have h := (weight_pos f n j).ne'
      have k := (weight_pos f n (j-r)).ne'
      field_simp
    simp [crossFlow,drift,a,b]
  simp [crossFlow,a]

omit [DecidableEq O] in
theorem flow_eq (A : Chart J O) (m : J → ℕ) (f : ℝ → ℝ) (n j : ℕ) :
    (flow n m (weight f n) (A.sample n) j).re / weight f n j =
    ∑ i, ∑ r ∈ Finset.range (m i), crossFlow f (m i) r (A.up i) (A.down i) n j := by
  simp only [flow,Complex.re_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    cross_eq (A.up i) (A.down i) n j (m i) r

omit [DecidableEq O] in
theorem Sample.flow_limit (s : Sample n j x) (hf : Continuous f) (ha : A.smooth)
    (e : Equilibrium f m A) :
    Tendsto (fun k => (flow (n k) m (weight f (n k)) (A.sample (n k)) (j k)).re /
      weight f (n k) (j k)) atTop (𝓝 0) := by
  simp only [flow_eq]
  have g := e.2 (position x) (position_mem x)
  rw [← g]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro r hr
  have b := Finset.mem_range.mp hr
  obtain ⟨l,u⟩ := e.1 i (Nat.zero_lt_of_lt b)
  exact s.cross_limit hf _ _ b (ha i).1 (ha i).2 l u

end FlagSplice
