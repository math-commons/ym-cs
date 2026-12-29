import BeamTelescope
import BeamTriplet
/-!
# One late triplet per lattice suffices for the limiting charged gap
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {C : ∀ i, Channel (n i)}
variable {r K : ℝ} {μ : FiniteMeasure Band}

structure Late (C : ∀ i, Channel (n i)) (d m : ℕ → ℕ) (r K : ℝ) : Prop where
  grows : Tendsto m atTop atTop
  fits : ∀ᶠ i in atTop, (m i+2)*d i ≤ n i
  test : ∀ᶠ i in atTop, bend (C i).curve (d i) (m i) ≤ K*r^(m i)

def OnGrid (C : ∀ i, Channel (n i)) (d : ℕ → ℕ) (μ : FiniteMeasure Band) : Prop :=
  ∀ j : ℕ, 0 < j → Tendsto (fun i => (C i).curve (j*d i)) atTop (𝓝 (heat μ j))

theorem OnGrid.limit (g : OnGrid C d μ) (j : ℕ) :
    Tendsto (fun i => bend (C i).curve (d i) (j+1)) atTop
      (𝓝 (stepDrop μ j - stepDrop μ (j+1))) := by
  have v := ((g (j+1) (by omega)).sub ((g (j+1+1) (by omega)).const_mul 2)).add
    (g (j+1+2) (by omega))
  have u : heat μ (↑(j+1:ℕ)) - 2*heat μ (↑(j+1+1:ℕ)) + heat μ (↑(j+1+2:ℕ)) =
      stepDrop μ j - stepDrop μ (j+1) := by
    unfold stepDrop
    push_cast
    rw [add_assoc (j:ℝ) 1 1,one_add_one_eq_two]
    ring
  rw [u] at v
  exact v

theorem Late.cut (h : Late C d m r K) (g : OnGrid C d μ) (q : 0 < r) (b : r < 1) :
    Cut μ r := by
  refine curvature (K:=(24+K)*r) q.le b (fun j => le_of_tendsto (g.limit j) ?_)
  filter_upwards [h.grows.eventually (eventually_ge_atTop (j+1)),h.fits,h.test] with i y l e
  rw [mul_assoc,mul_comm r,← pow_succ]
  exact (C i).triplet q y l e

#print axioms OnGrid.limit
#print axioms Late.cut

end Beam
end YMCS.Torus.WilsonLoop.Time
