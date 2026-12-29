import SignedFiveProductForm
/-! Each of the five signed total masses is eventually nonzero. -/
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
def fiveModulus (k : ℤ) (R : Selection) (q : Mesh 1) : Five.Box :=
  fun t x y => ‖acceptedMass k R (Five.enlarge t x y q)‖

lemma Reliable.five_exp (a : Reliable k R) (h : 0 < s) (e : Five.lines t x y) :
    ∀ᶠ q in Five.base 1 s, Real.exp (fiveAccepted k R q t x y) = fiveModulus k R q t x y := by
  have z (r : ℝ) (b : ((Five.factor r).val:ℝ) = r) : 0 < r := by
    rw [← b]
    positivity
  have l := cell_live (mul_pos (z _ e.1) h) (mul_pos (z _ e.2.1) h) (mul_pos (z _ e.2.2) h)
  filter_upwards [(e.follow 1 s).eventually (a.live l)] with q m₀
  refine Real.exp_log (norm_pos_iff.mpr ?_)
  rw [accepted_factor]
  exact mul_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) m₀)) (grid_nz k _)

lemma Reliable.product_event (a : Reliable k R) (h : 0 < s) :
    ∀ᶠ q in Five.base 1 s, ∀ u v : ℝ, 0 ≤ v → (products (fiveModulus k R q) u v ↔
      Five.delta (fiveAccepted k R q) ≤ u ∧ Real.exp (Five.logB (fiveAccepted k R q)) ≤ v) := by
  filter_upwards [a.five_exp h Five.pt111,a.five_exp h Five.pt113,a.five_exp h Five.pt133,
    a.five_exp h Five.pt333,a.five_exp h Five.pt222] with q j l f g i
  intro u v d
  rw [← products_iff _ d]
  simp only [products,j,l,f,g,i]

end YMCS.Marked.Shell.LocalPhase
end
