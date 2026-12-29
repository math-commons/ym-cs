import CellSeal
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


open scoped Matrix.Norms.Operator
attribute [local instance] mENorm

namespace Gate
variable {W} (T : Gate W I)

variable [Group X] [MeasurableSpace X]

def spliceValue (a : Patch X G m) (b : Patch X G n) (g : G) : Mat I :=
  (T.Q (lst b) * core W b) * W.P (fst b) (lst a) g * (core W a * (T.Q (fst a))ᴴ)

omit [MeasurableSpace X] in
lemma splice_cont :
    Continuous (fun z : (Patch X G m × Patch X G n) × G =>
      T.spliceValue z.1.1 z.1.2 z.2) := by
  have h := T.cont
  have c := core_cont (n := m) W
  have d := core_cont (n := n) W
  have p := W.p
  unfold spliceValue fst lst
  fun_prop

omit [MeasurableSpace X] in
lemma splice_formula {l : ℕ} (e : l = m+1+n) (a : Patch X G l) :
    T.sealed a = T.spliceValue (left e a) (right e a) (link e a) := by
  rw [sealed,splice W e,(borders e a).1,(borders e a).2]
  simp only [spliceValue,Matrix.mul_assoc]

variable [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure ν]
omit [MeasurableSpace X] in
lemma splice_average (a : Patch X G m) (b : Patch X G n) :
    (∫ g, T.spliceValue a b g ∂ν) = T.sealed b * T.sealed a := by
  have c : Continuous (W.P (fst b) (lst a)) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  unfold spliceValue
  rw [mean_sandwich (c.integrable_of_hasCompactSupport (.of_compactSpace _)),T.bond_mean]
  simp only [sealed, Matrix.mul_assoc]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
