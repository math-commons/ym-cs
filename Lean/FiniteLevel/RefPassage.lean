import RefMesh
/-!
# Two-mesh criterion for a full sequence of signed calibrated products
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


namespace Pattern
variable {r : ℕ} {P : Pattern r} (M : ℕ → Mesh P) (l : ℕ)

def reading (k : ℕ) := ((M k).sample l).normalized P.x P.y r

def comparison (p : ℕ → ℝ) : Prop :=
  let W := fun k => (M k).sample l
  ∀ᶠ k in atTop,
    ‖(W k).defect (W (k+1)) P.x P.y r‖ ≤
      p k * (‖(W k).denominator P.x P.y r‖ * ‖(W (k+1)).denominator P.x P.y r‖)

theorem passage (b : Tendsto (fun k => (M k).coupling) atTop atTop)
    (v : ∀ᶠ k in atTop, Real.log (M k).coupling ≤ LocalDet.BulkFree.volume (M k).shape)
    {p : ℕ → ℝ} (h : comparison M l p) (s : Summable p) :
    ∃ t : ℂ, Tendsto (reading M l) atTop (𝓝 t) := by
  obtain ⟨C,_,w⟩ := funded P l
  have e : ∀ᶠ k in atTop, ((M k).sample l).denominator P.x P.y r ≠ 0 := by
    filter_upwards [b.eventually (eventually_ge_atTop 4),v,b.eventually (eventually_gt_atTop C)]
      with k a d f using w _ a d f
  unfold comparison at h
  obtain ⟨k,hk⟩ := eventually_atTop.mp (e.and h)
  have c : Data.Compare (fun n => (M (n+k)).sample l) P.x P.y r (fun n => p (n+k)) := by
    intro n
    simpa only [show n+1+k=n+k+1 by omega] using (hk (n+k) (by omega)).2
  obtain ⟨t,u⟩ := c.limit ((summable_nat_add_iff k).mpr s) (fun n => (hk (n+k) (by omega)).1)
  exact ⟨t,(tendsto_add_atTop_iff_nat k).mp u⟩

end Pattern

#print axioms Pattern.passage

end Reference
end YMCS.Torus.WilsonLoop.Time
