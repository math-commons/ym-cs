import LoopStepBundleGram
/-!
# Gram crossing prices control every ordered reference product
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Matrix.Norms.L2Operator
open Real

variable {ι κ : Type*} [Fintype κ] {c : ℝ} {L : List ι}

lemma list_ledger (g : ι → ℝ) (d : L.Nodup) :
    (L.map g).sum = ∑ i ∈ L.toFinset, g i := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at d
    simp [ih d.2, d.1]

theorem gram_arc (f : ι → κ → ℝ) (d : L.Nodup)
    (u : ∀ X Y Z : List ι, L = X++Y++Z → crossing (gram f) L.toFinset Y.toFinset ≤ c) :
    Arc (ledger (gram f) L.toFinset) c 0 L := by
  have h (X Y Z : List ι) (e : L = X++Y++Z) :
      -c ≤ (Y.map (ledger (gram f) L.toFinset)).sum := by
    have hn : Y.Nodup := by
      rw [e,List.nodup_append,List.nodup_append] at d
      exact d.1.2.1
    have r : Y.toFinset ⊆ L.toFinset := by
      intro i h
      simp only [List.mem_toFinset] at *
      rw [e]
      simp [h]
    rw [list_ledger _ hn]
    exact (neg_le_neg (u X Y Z e)).trans (lower f r)
  exact ⟨h,fun X Y e => by simpa using h [] X Y (by simpa using e)⟩

theorem ordered_gram (f : ι → κ → ℝ) (D : ι → Mat) (n : ∀ i, ‖D i‖ ≤ 1)
    (d : L.Nodup) (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (u : ∀ X Y Z : List ι, L = X++Y++Z → crossing (gram f) L.toFinset Y.toFinset ≤ c) :
    ‖chain (ledger (gram f) L.toFinset) D L‖ ≤ Real.exp (4*c+32*c*mass D L) :=
  chain_bound (gram_arc f d u) hc hc' n

end Bundle
end Step

#print axioms Step.Bundle.list_ledger
#print axioms Step.Bundle.gram_arc
#print axioms Step.Bundle.ordered_gram

end YMCS.Torus.WilsonLoop.Time
