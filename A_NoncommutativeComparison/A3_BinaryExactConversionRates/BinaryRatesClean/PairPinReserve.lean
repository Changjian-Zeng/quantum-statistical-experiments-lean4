import PairPinLabel

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

theorem forget_mass {x : Space} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a : mass 0 x = p) (b : mass 1 x = q) : Rel x (label p q hp hq) := by
  have ne : x ≠ 0 := by
    intro e
    rw [e,map_zero] at a
    exact hp.ne a
  simpa only [a,b] using forget x ne

theorem label_average {x : Space} {p q : ℝ} {k : ℝ≥0} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (a : mass 0 x = k*p) (b : mass 1 x = k*q) :
    Rel x (k • label p q hp hq) := by
  rw [label_scale hp hq hk]
  exact forget_mass _ _ a b

def grouped (c d : Space) (u v : ℝ≥0) : Space :=
  c^3 + 2*c^2*d + u • (c*d*(c+d)) + v • (1:Space)

theorem grouped_sum (c d : Space) {u v w z : ℝ≥0} (h : u+v = 1) :
    grouped c d u w + grouped d c v z = (c+d)^3 + (w+z) • (1:Space) := by
  have a : u • (c*d*(c+d)) + v • (d*c*(d+c)) = c*d*(c+d) := by
    rw [mul_comm d c,add_comm d c,← add_smul,h,one_smul]
  unfold grouped
  rw [add_smul]
  calc
    _ = (c^3+2*c^2*d + (d^3+2*d^2*c)) + (u • (c*d*(c+d)) + v • (d*c*(d+c))) +
        (w • (1:Space) + z • (1:Space)) := by ac_rfl
    _ = _ := by rw [a]; ring

theorem grouped_eval {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (a : p+r = 1) (b : q+s = 1) (u w k : ℝ≥0)
    (hu : (u:ℝ) = (p*r^2+q*s^2)/(p*r+q*s))
    (hw : (w:ℝ) = p*r*q*s/(p*r+q*s)*(p+q))
    (hk : (k:ℝ) = 2*(p*r*q*s/(p*r+q*s))) :
    Rel (grouped (label p q hp hq) (label r s hr hs) u w) ((1+k) • label p q hp hq) := by
  apply label_average hp hq (by positivity)
  · simp only [grouped,map_add,map_mul,map_pow,map_ofNat,map_one,mass_scale,label_zero,a,
      NNReal.coe_add,NNReal.coe_one,hu,hw,hk]
    have den : 0 < p*r+q*s := by positivity
    field_simp
    rw [show r = 1-p by linarith,show s = 1-q by linarith]
    ring
  · simp only [grouped,map_add,map_mul,map_pow,map_ofNat,map_one,mass_scale,label_one,b,
      NNReal.coe_add,NNReal.coe_one,hu,hw,hk]
    have den : 0 < p*r+q*s := by positivity
    field_simp
    rw [show r = 1-p by linarith,show s = 1-q by linarith]
    ring

theorem label_reserve {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (a : p+r = 1) (b : q+s = 1) (_h : p < q) :
    let U := label p q hp hq + label r s hr hs
    ∃ k : ℝ≥0, 0 < k ∧ Rel (U^3 + k • (1:Space)) ((1+k) • U) := by
  intro U
  let u : ℝ≥0 := ⟨(p*r^2+q*s^2)/(p*r+q*s), by positivity⟩
  let v : ℝ≥0 := ⟨(r*p^2+s*q^2)/(r*p+s*q), by positivity⟩
  let w : ℝ≥0 := ⟨p*r*q*s/(p*r+q*s)*(p+q), by positivity⟩
  let z : ℝ≥0 := ⟨r*p*s*q/(r*p+s*q)*(r+s), by positivity⟩
  let k : ℝ≥0 := ⟨2*(p*r*q*s/(p*r+q*s)), by positivity⟩
  have e : u+v=1 := by
    apply NNReal.eq
    rw [NNReal.coe_add,NNReal.coe_one]
    change (p*r^2+q*s^2)/(p*r+q*s) + (r*p^2+s*q^2)/(r*p+s*q) = 1
    rw [mul_comm r p,mul_comm s q, ← add_div, div_eq_iff (by positivity)]
    rw [show r = 1-p by linarith,show s = 1-q by linarith]
    ring
  have f : w+z=k := by
    apply NNReal.eq
    rw [NNReal.coe_add]
    change p*r*q*s/(p*r+q*s)*(p+q) + r*p*s*q/(r*p+s*q)*(r+s) = 2*(p*r*q*s/(p*r+q*s))
    rw [mul_comm r p,mul_comm s q,show p*r*s*q=p*r*q*s by ring,← mul_add,
      show p+q+(r+s) = 2 by linarith,mul_comm]
  have g := grouped_eval hp hq hr hs a b u w k rfl rfl rfl
  have t : (k:ℝ) = 2*(r*p*s*q/(r*p+s*q)) := by
    rw [mul_comm r p,mul_comm s q,show p*r*s*q=p*r*q*s by ring]
    rfl
  have j := grouped_eval hr hs hp hq ((add_comm r p).trans a) ((add_comm s q).trans b) v z k rfl rfl t
  have y := rel_add g j
  rw [grouped_sum _ _ e,f,← smul_add] at y
  exact ⟨k,NNReal.coe_pos.mp (by change 0 < 2*(p*r*q*s/(p*r+q*s)); positivity),y⟩

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.forget_mass
#print axioms PinnedRates.Faithful.label_average
#print axioms PinnedRates.Faithful.grouped
#print axioms PinnedRates.Faithful.grouped_sum
#print axioms PinnedRates.Faithful.grouped_eval
#print axioms PinnedRates.Faithful.label_reserve