import SignedFiveIntegralForm
/-! Direct cofinal test on accepted integrals, sharp also at the thresholds. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
def integralTest (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ s u v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ d in atTop, products
    (fiveModulus k (activeRoute o p o.val θ) (testGrid o θ s d)) (u+ε) (v+ε)

theorem integral_screen (k : ℤ) (p : 0 < τ) (h : 0 < s) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (u : ℝ) (i : 0 ≤ v) :
    integralTest k o p θ s u v ↔
      passesFive (sequenceBox k (activeRoute o p o.val θ) o θ s) u v := by
  have a : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  have z := rung_grid_limit w t₀.le b₀ (cell_live h h h)
  unfold integralTest passesFive
  refine forall_congr' fun ε => forall_congr' fun pε => ?_
  have e := z.eventually (a.product_event h)
  constructor
  · intro f
    exact (f.and_eventually e).mono fun _ y₀ =>
      (y₀.2 _ _ (add_nonneg i pε.le)).mp y₀.1
  intro f
  exact (f.and_eventually e).mono fun _ y₀ =>
    (y₀.2 _ _ (add_nonneg i pε.le)).mpr y₀.1

theorem integral_iff (p : 0 < τ) (h : 0 < s) (c : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 < θ) (b₀ : θ < 1) (u : ℝ) (i : 0 ≤ v) :
    integralTest k o p θ s u v ↔
      Five.delta (Five.box P s) ≤ u ∧ Real.exp (Five.logB (Five.box P s)) ≤ v :=
  (integral_screen k p h w t₀ b₀ u i).trans (passes_iff
    (reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k) h c w t₀.le b₀ u v)

end YMCS.Marked.Shell.LocalPhase
end
