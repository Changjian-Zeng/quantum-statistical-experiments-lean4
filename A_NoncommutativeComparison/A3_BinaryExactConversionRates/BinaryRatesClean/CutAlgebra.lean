import CornerMap
import CornerRestrict

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I H D F : Type} [Fintype I] [Fintype H] [Fintype D] [Fintype F]
    [DecidableEq I] [DecidableEq H] [DecidableEq D] [DecidableEq F]
    {x : H → Sq I} {P : Matrix I D ℂ} {J : Matrix H F ℂ}

omit [DecidableEq I] in
theorem cut_compress (hx : BasisOrtho x)
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l)
    {Y : Sq I} (hy : Y ∈ Submodule.span ℂ (Set.range x)) :
    Pᴴ * Y * P ∈ leftSpace (cutColumn (basisK x) P J) := by
  have act := basis_intertwine hx (T := Y) (fun j =>
    hm hy (Submodule.subset_span (Set.mem_range_self j)))
  exact ⟨Jᴴ * leftRep x Y * J,cut_intertwine hp hj hc act⟩

omit [DecidableEq I] in
theorem cut_embedded (hx : BasisOrtho x)
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l)
    {Y : Sq D} (hy : P * Y * Pᴴ ∈ Submodule.span ℂ (Set.range x)) :
    Y ∈ leftSpace (cutColumn (basisK x) P J) := by
  have e := cut_compress hx hm hp hj hc hy
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul,Matrix.mul_assoc,hp,
    Matrix.mul_one] at e

omit [DecidableEq I] in
theorem cut_mass_mem (hx : BasisOrtho x)
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {U}, U ∈ Submodule.span ℂ (Set.range x) → Uᴴ ∈ Submodule.span ℂ (Set.range x))
    (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l) :
    Pᴴ * center_mass x * P ∈ leftSpace (cutColumn (basisK x) P J) := by
  have gen (j : H) : x j ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self j)
  exact cut_compress hx hm hp hj hc
    (Submodule.sum_mem _ fun j _ => hm (gen j) (hs (gen j)))

theorem cut_recover_mem (hx : BasisOrtho x)
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {U}, U ∈ Submodule.span ℂ (Set.range x) → Uᴴ ∈ Submodule.span ℂ (Set.range x))
    (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l)
    (A : Sq F) :
    (∑ l, cutColumn (basisK x) P J l * A * (cutColumn (basisK x) P J l)ᴴ) ∈
      leftSpace (cutColumn (basisK x) P J) := by
  have e := cut_compress hx hm hp hj hc (recover_mem hx hm hs (J*A*Jᴴ))
  rw [recover,kraus_channel_apply,Matrix.mul_sum,Matrix.sum_mul] at e
  simpa only [cutColumn,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using e

end RegularBridge
#print axioms RegularBridge.cut_compress
#print axioms RegularBridge.cut_embedded
#print axioms RegularBridge.cut_mass_mem
#print axioms RegularBridge.cut_recover_mem
