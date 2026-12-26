import JointRepeat

noncomputable section
namespace LieMemory
open Matrix Filter BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Topology
variable {d h k l f p q b u : ℕ} {X : Fin h → Space d} {Z : Fin h → Space k}
  {Y : Fin h → Space f} {T : Fin h → Space l} {A : Fin h → Space b} {r : ℝ}

private def singleRegister (d : ℕ) : (Fin 1 → Fin d) ≃ Fin d where
  toFun x := x 0
  invFun i _ := i
  left_inv x := funext fun j => congrArg x (Subsingleton.elim 0 j)
  right_inv _ := rfl

private theorem single_matrix (M : Space d) :
    tensorPowerMat M 1 = M.submatrix (singleRegister d) (singleRegister d) := by
  ext x y
  rw [tensorPowerMat_apply,Fin.prod_univ_one]
  rfl

theorem copies_transfer (xz : Exact X Z) (n : ℕ) : Exact (copies X n) (copies Z n) := by
  induction n with
  | zero =>
    let : Nonempty (Fin 0 → Fin k) := ⟨Fin.elim0⟩
    refine ⟨CPTPMap.depolarizing _ _, fun i => ?_⟩
    unfold copies
    rw [CPTPMap.depolarizing_apply,tensorPowerMat_trace]
    ext a b
    have hab : a = b := funext fun t => Fin.elim0 t
    simp [tensorPowerMat_apply,hab]
  | succ n ih =>
    apply exact_add (X := X) (Y := Z) (k := 1) (l := 1) ih
    obtain ⟨Φ,hΦ⟩ := xz
    exact ⟨relabel (singleRegister d) (singleRegister k) Φ,fun i => by
      dsimp only
      rw [single_matrix,single_matrix,relabel_apply,hΦ]⟩

section
variable {ι ο γ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype γ] [DecidableEq γ] {L : Fin h → Matrix ι ι ℂ} {M : Fin h → Matrix ο ο ℂ}
    {N : Fin h → Matrix γ γ ℂ}

private theorem compose_rows (F : Exact L M) (G : Exact M N) : Exact L N := by
  obtain ⟨Φ,hΦ⟩ := F
  obtain ⟨Ψ,hΨ⟩ := G
  exact ⟨Ψ.comp Φ,fun i => by rw [CPTPMap.comp_apply,hΦ,hΨ]⟩

private theorem precompose_rows (F : Exact L M) (G : RankExact u M N) :
    RankExact u L N := by
  obtain ⟨Φ,hΦ⟩ := F
  obtain ⟨Ψ,hr,hΨ⟩ := G
  refine ⟨Ψ.comp Φ,fun j => ?_,fun i => by rw [CPTPMap.comp_apply,hΦ,hΨ]⟩
  exact (rank_mul_le_left _ _).trans (hr (finProdFinEquiv.symm j).1)
end

theorem cross_transfer {aux : Bool} (xz : Exact X Z) (ty : Exact T Y)
    (e : Cross aux Z T q p u) : Cross aux X Y q p u := by
  have L := copies_transfer xz q
  have R := copies_transfer ty p
  refine ⟨e.1,?_⟩
  rcases e.2 with F | ⟨ha,a,B,hB,F⟩
  · exact Or.inl (chain (precompose_rows L F) R)
  have id : Exact B B := ⟨CPTPMap.id _,fun _ => CPTPMap.id_apply _⟩
  exact Or.inr ⟨ha,a,B,hB,chain (precompose_rows (exact_kron L id) F) (exact_kron R id)⟩

theorem exchange_transfer (xz : Exact X Z) (ty : Exact T Y)
    (e : Exact (copies Z q) (copies T p)) : Exact (copies X q) (copies Y p) :=
  compose_rows (copies_transfer xz q) (compose_rows e (copies_transfer ty p))

theorem varying_transfer (xz : Exact X Z) (ty : Exact T Y)
    (e : VaryingSeq Z T r) : VaryingSeq X Y r := by
  obtain ⟨N,M,hn,hm,he⟩ := e
  exact ⟨N,M,hn,hm,fun j => (he j).imp fun _ H => cross_transfer xz ty H⟩

theorem ordinary_transfer (xz : Exact X Z) (ty : Exact T Y)
    (e : OrdinarySeq Z T r) : OrdinarySeq X Y r := by
  obtain ⟨N,M,hn,hm,he⟩ := e
  exact ⟨N,M,hn,hm,fun j => exchange_transfer xz ty (he j)⟩

theorem specified_transfer (xz : Exact X Z) (ty : Exact T Y)
    (e : SpecifiedSeq Z T A r) : SpecifiedSeq X Y A r := by
  obtain ⟨N,M,hn,hm,he⟩ := e
  have id : Exact A A := ⟨CPTPMap.id _,fun _ => CPTPMap.id_apply _⟩
  exact ⟨N,M,hn,hm,fun j => compose_rows (exact_kron (copies_transfer xz (N j)) id)
    (compose_rows (he j) (exact_kron (copies_transfer ty (M j)) id))⟩

end LieMemory
