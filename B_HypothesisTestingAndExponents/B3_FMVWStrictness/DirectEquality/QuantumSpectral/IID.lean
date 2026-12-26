import QuantumSpectral.OptimalLevel
import QuantumSpectral.RightLimit
import QuantumSpectral.Whole
import QuantumSpectral.SymCount

noncomputable section
namespace QuantumSpectral
open Matrix Filter ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable (X : I → Mat (Fin m)) (Y : J → Mat (Fin m))

def iid (n : ℕ) (i : I) : Mat (Fin (m^n)) := matTensorPow (X i) n

def FullBlocks (E : ∀ n, Blocks (sumRows (iid X) n)) : Prop :=
  ∀ n, Function.Injective (E n).wt ∧ (∀ i, (E n).proj i ≠ 0) ∧
    (∑ i, (E n).proj i) = 1 ∧ (E n).size ≤ (n+1)^(m^2)

theorem iid_blocks (hx : ∀ i, (X i).PosSemidef) :
    ∃ E : ∀ n, Blocks (sumRows (iid X) n), FullBlocks X E := by
  have h (n : ℕ) : ∃ G : Blocks (sumRows (iid X) n),
      Function.Injective G.wt ∧ (∀ i, G.proj i ≠ 0) ∧ (∑ i, G.proj i) = 1 ∧
      G.size ≤ (n+1)^(m^2) := by
    obtain ⟨ha,mem⟩ := sum_iid X hx n
    obtain ⟨k,a,P,inj,nn,hp,ne,op,eq,sub,one,_⟩ :=
      whole_complete ha (isUnitalStarSubalg_symSubalg m n) mem
    refine ⟨⟨k,a,P,nn,hp,op,eq⟩,inj,ne,one,?_⟩
    simpa using sym_count P hp ne op sub
  choose E hE using h
  exact ⟨E,hE⟩

variable [Nonempty I] [Nonempty J]

theorem iid_direct (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef) :
    ∃ (E : ∀ n, Blocks (sumRows (iid X) n)) (F : ∀ n, Blocks (sumRows (iid Y) n)),
      FullBlocks X E ∧ FullBlocks Y F ∧
      ∀ (o : Bool) (r : ℝ),
        (direct (iid X) (iid Y) o r =
          ⨆ q : ℝ, ⨆ (_ : r < q), profile (iid X) (iid Y) E F o q) ∧
        Tendsto (profile (iid X) (iid Y) E F o) (𝓝[>] r)
          (𝓝 (direct (iid X) (iid Y) o r)) := by
  obtain ⟨E,hE⟩ := iid_blocks X hx
  obtain ⟨F,hF⟩ := iid_blocks Y hy
  refine ⟨E,F,hE,hF,fun o r => ?_⟩
  have card (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, (Fintype.card (Points (E n) (F n)) : ℝ) ≤ scale ε n := by
    apply (poly_scale (m^2 + m^2) he).mono
    intro n hn
    apply le_trans _ hn
    have k := Nat.mul_le_mul (hE n).2.2.2 (hF n).2.2.2
    rw [pow_add]
    simp only [Points,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast k
  have eq := direct_eq (iid X) (iid Y) E F o r
    (fun n i => iid_positive (hx i) n) (fun n j => iid_positive (hy j) n) card
  refine ⟨eq,?_⟩
  rw [eq]
  exact right_limit o r (fun n => leftMass (E n) (F n)) (fun n => rightMass (E n) (F n))

end QuantumSpectral
