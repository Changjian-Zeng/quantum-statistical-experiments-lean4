import QuantumCommon.BinMatch
import QuantumCommon.BinGrid
import QuantumCommon.BinRoute
import QuantumCommon.BinPadding

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

theorem binScreen_match {A : Sq H} {R : Sq D} {V : Matrix D H ℂ}
    (ha : A.PosDef) (hr : R.PosDef) (hv : Vᴴ * V = 1)
    (h : R * V = (4:ℂ) • (V * A)) : ∃ K, BinScreen A R 1 V K := by
  obtain ⟨k,b,r,hr',hu,hw,hx,hy⟩ := binGrid_common _ hr.1.eigenvalues ha.eigenvalues_pos
  refine ⟨k,ha,hr,_,_,r,hr',hu,hw,hx,hy,?_⟩
  rw [Matrix.mul_one]
  refine binMatch_interval _ _ _ _ b ?_ ?_ (binMatch_basis ha.1 hr.1 h)
  · rw [conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self _
  · have g : (hr.1.eigenvectorUnitary : Sq D) * (hr.1.eigenvectorUnitary : Sq D)ᴴ = 1 :=
      Unitary.coe_mul_star_self _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ V, g, Matrix.one_mul, hv]

/-- A direct screen on two specified spaces with the input anchor left
unchanged. Its environment dimension is fixed by the two spaces. -/
def BinDirect (A : Fin 2 → Sq H) (B : Fin 2 → Sq D) (K : ℕ) (c : ℝ) : Prop :=
  ∃ (V : Matrix (D × Fin (Fintype.card (H × D))) H ℂ) (hV : Vᴴ * V = 1)
    (R : Sq (D × Fin (Fintype.card (H × D)))),
    (CPTPMap.ofIsometry V hV).apply (A 1) = B 1 ∧
    ((c:ℂ) • B 0 - (binChannel_drop D _).apply R).PosSemidef ∧
    BinScreen (A 0) R 1 V K

theorem binDirect_of_exact {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}
    (ha : (A 0).PosDef) (hb : (B 0).PosDef) (h : Exact A B) (hc : 4 < c) :
    ∃ K, BinDirect A B K c := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨V,hV,R,he,hr,hm,ht⟩ := binPadding ha hb T (hT 0) hc
  obtain ⟨k,hk⟩ := binScreen_match ha hr hV hm
  exact ⟨k,V,hV,R,(he _).trans (hT 1),ht,hk⟩

theorem binDirect_witness {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}
    (ha : IsQuantumState (A 0)) (hb : IsQuantumState (B 0)) (hc : 1 ≤ c)
    (pre : Exact (fun i => tensorPowerMat (X i) n) A)
    (post : Exact B (fun i => tensorPowerMat (Y i) m))
    (h : BinDirect A B K c) : Nonempty (BinWitness X Y n m K c) := by
  obtain ⟨V,hV,R,he,hm,hi⟩ := h
  have e : ![A 0, (1 : Sq H) * A 1 * (1 : Sq H)ᴴ] = A := by
    funext i
    fin_cases i <;> simp
  have f : ![B 0, (CPTPMap.ofIsometry V hV).apply (A 1)] = B := by
    rw [he]
    funext i
    fin_cases i <;> rfl
  exact ⟨{
    H := H, D := D, E := Fin (Fintype.card (H × D)), W := H,
    A := A 0, B := B 0, Z := A 1, R := R, J := 1, V := V, inState := ha, outState := hb,
    isoJ := (by simp), isoV := hV, scale := hc, pre := (by rw [e]; exact pre),
    post := (by rw [f]; exact post), marginal := hm, screen := hi }⟩

end QuantumCommon
