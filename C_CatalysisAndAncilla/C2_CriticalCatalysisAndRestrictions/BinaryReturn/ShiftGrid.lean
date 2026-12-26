import ShiftJet

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {c : ℝ} {z : J → ℝ}

def mesh (c : ℝ) (n : ℕ) := c / ((n:ℝ)+1)

def index (c : ℝ) (z : J → ℝ) (n : ℕ) (j : J) :=
  if z j = c then n+1 else ⌊z j / mesh c n⌋₊

def lattice (c : ℝ) (z : J → ℝ) (n : ℕ) :=
  realShift (index c z n) (mesh c n)

theorem mesh_pos (hc : 0 < c) (n : ℕ) : 0 < mesh c n := by unfold mesh; positivity

theorem mesh_mul (c : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ)*mesh c n = c := by
  rw [mesh,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

theorem mesh_limit (c : ℝ) : Tendsto (mesh c) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

omit [Fintype J] in
theorem lattice_eq (e : ∀ j, z j = c) (n : ℕ) : lattice c z n = z := by
  ext i
  simp only [lattice,realShift,index,e,ite_true,mesh_mul]

omit [Fintype J] in
theorem lattice_limit (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) :
    Tendsto (lattice c z) atTop (𝓝 z) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => z i - mesh c n) atTop (𝓝 (z i)) by
      simpa using (mesh_limit c).const_sub (z i)) tendsto_const_nhds
  · intro n
    dsimp only [lattice,realShift,index]
    split
    · rw [mesh_mul,‹z i = c›]
      exact sub_le_self _ (mesh_pos hc n).le
    have b := (div_lt_iff₀ (mesh_pos hc n)).mp (Nat.lt_floor_add_one (z i / mesh c n))
    linarith
  intro n
  dsimp only [lattice,realShift,index]
  split
  · rw [mesh_mul,‹z i = c›]
  exact (le_div_iff₀ (mesh_pos hc n)).mp (Nat.floor_le (div_nonneg (hz i) (mesh_pos hc n).le))

omit [Fintype J] in
theorem open_lattice (hc : 0 < c) (hz : ∀ j, 0 ≤ z j)
    {P : ℝ → (J → ℝ) → Prop} (h : ∀ᶠ x in 𝓝 (t,z), P x.1 x.2) :
    ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧ ∀ᶠ n in atTop, ∀ x ∈ W, P x (lattice c z n) := by
  rw [nhds_prod_eq] at h
  obtain ⟨u,a,v,b,g⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨W,d,o,k⟩ := mem_nhds_iff.mp a
  refine ⟨W,o,k,?_⟩
  filter_upwards [lattice_limit hc hz b] with n e
  exact fun x hx => @g (x,lattice c z n) ⟨d hx,e⟩

end SlopeSufficiency
