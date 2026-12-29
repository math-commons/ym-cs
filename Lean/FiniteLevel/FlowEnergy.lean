import DiskGate
import SharpPhysical
/-!
# The signed logarithmic derivative is the negative sum of plaquette means
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest

def mean (k : ℤ) (β : ℝ) (e : Place N) :=
    (expectation β k (fun U => (SiteCut.mark true e U:ℂ))).re

def energySum (k : ℤ) (N : Shape) (β : ℝ) := ∑ e : Place N, mean k β e

lemma negative (N : Shape) (k : ℤ) (β : ℝ) : Stencil.slope N k β = -energySum k N β := by
  have e : (expectation (N:=N) β k heatSource) =
      -(∑ x : Place N, expectation β k (fun U => (SiteCut.mark true x U:ℂ))) := by
    unfold expectation heatSource
    rw [← Finset.sum_div,← integral_finsetSum,← neg_div,← integral_neg]
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun U => by
        dsimp only
        rw [← Finset.mul_sum,← Complex.ofReal_sum,sum_mark,mul_neg])
    intro x _
    exact ((density_continuous _ _).mul (Complex.continuous_ofReal.comp
      (mark_cont true x))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Stencil.slope,e,Complex.neg_re,Complex.re_sum]
  rfl

theorem derivative (N : Shape) (k : ℤ) (p : 0 ≤ β) :
    HasDerivAt (fun t => Real.log (Z N t k).re) (-energySum k N β) β := by
  rw [← negative]
  exact logarithmic N k p

lemma single_cost (d : EvenBox N) {D c : ℝ} (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (e : Place N) :
    |mean k β e| ≤ 2*exp c/β := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa using Mirror.mean_defect d p b w ([] : List (Layer N 2)) e

#print axioms negative
#print axioms derivative
#print axioms single_cost

end YMCS.Marked.FiniteLevel.Flow
