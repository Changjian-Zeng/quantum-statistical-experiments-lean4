import CenterZero

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {m : K → ℕ} {A : Chart K O} {t d : ℝ} {W : Set ℝ}

omit [Fintype K] [Fintype O] [DecidableEq O] in
theorem Chart.regular.adjoin (a : A.regular W) {C : ℝ → Matrix O O ℂ} (c : ContinuousOn C W) :
    (A.adjoin C).regular W := by
  rintro (_|i)
  · exact ⟨c,continuousOn_const⟩
  exact a i

omit [DecidableEq O] in
theorem Chart.regular.replacement (a : A.regular W) (m : K → ℕ)
    (hs : Continuous s) (h d : ℝ) (U V : Matrix O O ℂ) :
    ContinuousOn (FlagSplice.replacement m A U V s h d) W := by
  have e : ContinuousOn (fun t => rowImage m A (s t) h t) W := by
    unfold rowImage
    apply continuousOn_finsetSum
    intro i _
    exact (((continuous_const.mul (hs.mul continuous_const)).rexp.continuousOn).smul
      (a i).1).add (((continuous_const.mul (hs.mul continuous_const)).rexp.continuousOn).smul
      (a i).2)
  have z : Continuous (center V) := by
    unfold center trace
    fun_prop
  exact (continuousOn_const.sub (z.comp_continuousOn e)).add continuousOn_const

omit [Fintype I] [DecidableEq O] in
theorem Sector.regular.restore {T : Sector I O} (a : T.regular W)
    (hs : Continuous s) (h d : ℝ) (U V : Matrix O O ℂ) :
    (T.restore U V s h d).regular W :=
  ⟨a.1.adjoin continuousOn_const,a.2.1.adjoin (a.2.1.replacement _ hs h d _ _),
   a.2.2.adjoin (a.2.2.replacement _ (hs.sub continuous_const) h d _ _)⟩

end FlagSplice
