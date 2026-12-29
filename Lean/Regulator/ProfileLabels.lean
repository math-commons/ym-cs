import ProfileNorm
/-! Change the order in which external marks are collected. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}

lemma Tight.labels (a : Tight A f) (q : ∀ i, B i = A i) : Tight B f := by
  rw [funext q]; exact a

lemma Tight.reorder (a : Tight A f) (q : ∀ i, B i = A i) (p : ∀ i, g i = f i) :
    Tight B g := (a.labels q).by_eq p

end YMCS.Variation
end
