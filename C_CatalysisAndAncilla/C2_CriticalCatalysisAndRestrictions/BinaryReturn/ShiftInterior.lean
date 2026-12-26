import ShiftSupport
import ShiftJet
import ShiftLimit

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {P Z : Matrix O O ℂ} {α : ℝ}

def orient (v : J → ℝ) (M : J → Matrix O O ℂ) : Jet J O :=
  ⟨fun i => if 0 ≤ v i then M i else 0,fun i => if 0 ≤ v i then 0 else M i⟩

omit [Fintype O] [DecidableEq O] in
theorem orient_total (v : J → ℝ) (M : J → Matrix O O ℂ) :
    (orient v M).total = ∑ i, M i :=
  Finset.sum_congr rfl fun i _ => by by_cases e : 0 ≤ v i <;> simp [orient,e]

omit [DecidableEq O] in
theorem orient_moment (v : J → ℝ) (M : J → Matrix O O ℂ) (s : ℝ) :
    (orient v M).moment (fun i => |v i|) s =
      ∑ i, factor s (v i) * (M i).trace.re := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : 0 ≤ v i
  · simp [orient,e,abs_of_nonneg e]
  simp [orient,e,abs_of_neg (lt_of_not_ge e)]

omit [DecidableEq O] [Fintype O] in
theorem orient_output (v : J → ℝ) (M : J → Matrix O O ℂ) (s : ℝ) :
    (orient v M).output (fun i => |v i|) s =
      ∑ i, exp (s * v i) • M i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : 0 ≤ v i
  · simp [orient,e,abs_of_nonneg e]
  simp [orient,e,abs_of_neg (lt_of_not_ge e)]

def projected (M : Instrument I O) (P V : Matrix O O ℂ) (X : Matrix I I ℂ) (α : ℝ) :=
  orient M.move fun i => α • compress P V (M.branch X i)

def incident (M : Instrument I O) (α : ℝ) :=
  orient M.move fun i => α • ((M.K i)ᴴ * M.K i)

omit [DecidableEq O] [Fintype I] in
theorem incident_total (M : Instrument I O) (α : ℝ) :
    (incident M α).total = α • (1 : Matrix I I ℂ) := by
  rw [incident,orient_total,← Finset.smul_sum,M.tp]

omit [DecidableEq O] in
theorem projected_moment (M : Instrument I O) (P : Matrix O O ℂ) (tv : V.trace = 1)
    (X : Matrix I I ℂ) (α s : ℝ) :
    (projected M P V X α).moment (fun i => |M.move i|) s = α * M.moment X s := by
  rw [projected,orient_moment,Instrument.moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,compress_trace tv]
    ring

theorem projected_center (M : Instrument I O) (f : Frame U V P) (tv : V.trace = 1)
    (X : Matrix I I ℂ) (α s : ℝ) :
    center V ((projected M P V X α).output (fun i => |M.move i|) s) =
      α • center V (P * M.shifted X s * P) := by
  rw [projected,orient_output,center_sum,Instrument.shifted,Matrix.mul_sum,Matrix.sum_mul,
    center_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [center_mul,center_mul,compress_center f tv,Matrix.mul_smul,Matrix.smul_mul,
      center_mul,smul_comm]

theorem projected_limit {M : ℝ → Instrument I O} (f : Frame U V P) (tv : V.trace = 1)
    (α : ℝ) (m : Tendsto (fun δ => (M δ).shifted X s) (𝓝[>] 0) (𝓝 Z))
    (z : P*Z*P = Z) :
    Tendsto (fun δ => α • center V Z -
      center V ((projected (M δ) P V X α).output (fun i => |(M δ).move i|) s))
      (𝓝[>] 0) (𝓝 0) := by
  simp only [projected_center _ f tv]
  have a : Continuous (fun L => α • center V (P*L*P)) := by
    unfold center trace
    fun_prop
  have b := (a.continuousAt.tendsto.comp m).const_sub (α • center V Z)
  simpa only [z,sub_self,Function.comp_def] using b

end SlopeSufficiency
