import AngleTags

noncomputable section
namespace ConsumerAT
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

def rays (x : ℝ) := fun i => vecProj (jdGramRays x i)

theorem states {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : ∀ i, IsQuantumState (rays x i) :=
  fun i => jdGram_ray_state (by simp [jdGram_overlap hx.le hu])

theorem test {x y t : ℝ} {a b : ℕ}
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1)
    (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) (hb : 0 < b) :
    JdSupply (rays x) (rays t) (rays y) a b ↔ x^a ≤ y^b := by
  have Z := states hx hx'
  have Y := states hy hy'
  have hX := atReturn_nonzero hx hx'
  have hY := atReturn_nonzero hy hy'
  exact (atCompare_supply Z Y hX hY ht ht' ha hb).trans
    ((atCompare_order Z Y hX hY).trans (atReturn_order hx hx' hy hy'))

theorem equality (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    JdSupply (rays (1/2)) (rays t) (rays (1/4)) 2 1 := by
  apply (test (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht hu (by decide) (by decide)).mpr
  norm_num

theorem strict (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    ¬ JdSupply (rays (1/2)) (rays t) (rays (1/4)) 1 1 := by
  intro h
  have h' := (test (x := 1/2) (y := 1/4) (a := 1) (b := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht hu (by decide) (by decide)).mp h
  norm_num at h'

theorem freeFlag :
    JdSupply (rays 1) (rays 0) (rays (1/2)) 1 1 ∧ ¬ AtCompare (rays 1) (rays (1/2)) 1 1 :=
  atCompare_zero.2.2.2.2.2.2

variable {I : Type} [Fintype I] [DecidableEq I] {Z S : Fin 2 → Sq I}

theorem flat {a t : ℝ} (hZ : ∀ i, IsQuantumState (Z i))
    (ha : 0 < a) (hs : ∀ i, (S i).IsHermitian) (hd : ∀ i, S i*S i = S i)
    (hz : ∀ i, Z i = (a:ℂ) • S i) (ht : 0 < t)
    (hp : S 0*S 1*S 0 = ((t^2:ℝ):ℂ) • S 0)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    atG Z u v = -2*log t :=
  ((atForward_flat hZ ha hs hd hz ht hp).schatten hZ hu hv).symm

theorem origin : atG (rays (1/2)) 0 0 = 2*log 2 := by
  have hZ := states (x := 1/2) (by norm_num) (by norm_num)
  have ht := atReturn_read_rays (t := 1/2) (by norm_num) (by norm_num)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h := ht.schatten hZ h0 h0
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  rw [← h]
  ring

end ConsumerAT

#print axioms ConsumerAT.rays
#print axioms ConsumerAT.states
#print axioms ConsumerAT.test
#print axioms ConsumerAT.equality
#print axioms ConsumerAT.strict
#print axioms ConsumerAT.freeFlag
#print axioms ConsumerAT.flat
#print axioms ConsumerAT.origin
