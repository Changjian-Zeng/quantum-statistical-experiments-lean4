import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {k i : ℕ} {z u v : ℝ}

theorem winSum_reverse (hz : 0 < z) (hi : i ≤ k+1) :
    binSum z (k+1-i) + z^k * binSum (1/z) i = binSum z (k+1) := by
  induction i with
  | zero => simp [binSum]
  | succ i ih =>
    specialize ih (by omega)
    have e : z^k * (1/z)^i = z^(k-i) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz.ne'), ← pow_add,
        Nat.sub_add_cancel (show i ≤ k by omega)]
    rw [show k+1-(i+1) = k-i by omega, binSum_step (1/z), mul_add, e]
    rw [show k+1-i = k-i+1 by omega, binSum_step] at ih
    linarith

theorem winBand_reverse {F G : ℕ → ℝ} {c : ℝ} (h : WinBand k F)
    (hs : ∀ i, i ≤ k → G i + F (k-i) = c) : WinBand k G := by
  obtain ⟨z,a,b,hl,hr,hb,h⟩ := h
  have hz : 0 < z := by linarith
  refine ⟨1/z,c-a-b*binSum z (k+1),b*z^k,(le_div_iff₀ hz).mpr (by linarith),
    (div_le_iff₀ hz).mpr (by linarith),by positivity,fun i hi => ?_⟩
  have h1 := winSum_reverse (k := k) (i := i) hz (by omega)
  have h2 := winSum_reverse (k := k) (i := i+1) hz (by omega)
  rw [show k+1-i=k-i+1 by omega] at h1
  rw [show k+1-(i+1)=k-i by omega] at h2
  obtain ⟨hu,hv⟩ := h (k-i) (by omega)
  constructor
  · linarith only [hs i hi, hv, congrArg (b * ·) h1]
  · linarith only [hs i hi, hu, congrArg (b * ·) h2]

theorem winG_inverse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x*y=1) :
    binG x + binG y = 1 := by
  unfold binG
  field_simp
  linarith

theorem winG_flip (hu : 0 < u) (hv : 0 < v) (hi : i ≤ k) (h : 2^k*u*v=1) :
    binG (2^i*u) + binG (2^(k-i)*v) = 1 := by
  apply winG_inverse (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi, ← mul_assoc, h]

theorem winEight_extend (low : ∀ {x : ℝ}, 0 < x → x ≤ 1/16 →
    WinBand 8 (fun i => binG (2^i*x))) (hu : 0 < u) :
    WinBand 8 (fun i => binG (2^i*u)) := by
  by_cases h : u ≤ 1/16
  · exact low hu h
  let v := 1/(256*u)
  have hv : 0 < v := by unfold v; positivity
  have he : v ≤ 1/16 := (div_le_iff₀ (by positivity : 0 < 256*u)).mpr (by linarith)
  exact winBand_reverse (c := 1) (low hv he) (fun _ hi =>
    winG_flip hu hv hi (by unfold v; field_simp; norm_num))

def winDouble (u : ℝ) : ℝ := binG u + binG (16*u)

theorem winDouble_flip (hu : 0 < u) (hv : 0 < v) (hi : i ≤ k) (h : 2^k*u*(16*v)=1) :
    winDouble (2^i*u) + winDouble (2^(k-i)*v) = 2 := by
  have e := winG_flip hu (show 0 < 16*v by positivity) hi h
  have e' := winG_flip (show 0 < 16*u by positivity) hv hi (by linarith)
  rw [show (2:ℝ)^(k-i)*(16*v)=16*(2^(k-i)*v) by ring] at e
  rw [show (2:ℝ)^i*(16*u)=16*(2^i*u) by ring] at e'
  unfold winDouble
  linarith only [e,e']

theorem winTen_extend (low : ∀ {x : ℝ}, 0 < x → x ≤ 1/128 →
    WinBand 10 (fun i => winDouble (2^i*x))) (hu : 0 < u) :
    WinBand 10 (fun i => winDouble (2^i*u)) := by
  by_cases h : u ≤ 1/128
  · exact low hu h
  let v := 1/(16384*u)
  have hv : 0 < v := by unfold v; positivity
  have he : v ≤ 1/128 := (div_le_iff₀ (by positivity : 0 < 16384*u)).mpr (by linarith)
  exact winBand_reverse (c := 2) (low hv he) (fun _ hi =>
    winDouble_flip hu hv hi (by unfold v; field_simp; norm_num))
end QuantumCommon
