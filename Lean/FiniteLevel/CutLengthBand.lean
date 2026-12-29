import CutLengthZero
/-!
# Uniform centered transforms and zero exclusion on the thermal lattices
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
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

def slab (n m i : ℕ) (a : ℕ × ℝ) := unitBox n m a.1 i
def couplingAt (a : ℕ × ℝ) := base a.1 * a.2

theorem regime (l n m : ℕ) (u : 1 ≤ B) {i : ℕ} (e : i = 1 ∨ i = 2) :
    Regime (window B) (slab n m i) l couplingAt := by
  constructor
  · exact eventually_prod_principal_iff.mpr (preparation n m i u)
  · refine tendsto_atTop.2 fun A => eventually_prod_principal_iff.mpr ?_
    have g := (base_top.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop
      (by norm_num : (0:ℝ) < 1/4)
    filter_upwards [g.eventually (eventually_ge_atTop A)] with j w x _
    exact w.trans ((side_ge n m j i).trans (SiteCut.Detour.Sharp.axis_volume _ _))
  intro d a ε p
  refine eventually_prod_principal_iff.mpr ?_
  rcases e with rfl|rfl
  · exact intensive a l n m u p
  exact long a l n m u p

theorem center_band (l n m : ℕ) (u : 1 ≤ B) {i : ℕ} (e : i = 1 ∨ i = 2)
    (t : ℝ) (p : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, ∀ z : ℂ,
      ‖z‖ ≤ t * (base j*x / BulkFree.volume (unitBox n m j i)) →
        ‖centered (unitBox n m j i) l (base j*x) z - 1‖ < δ :=
  eventually_prod_principal_iff.mp ((regime l n m u e).center t p)

theorem clear_band (l n m : ℕ) (u : 1 ≤ B) {i : ℕ} (e : i = 1 ∨ i = 2) (t : ℝ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, ∀ s : ℂ,
      ‖s-↑(base j*x)‖ ≤ t * (base j*x / BulkFree.volume (unitBox n m j i)) →
        complexZ (unitBox n m j i) s l ≠ 0 :=
  eventually_prod_principal_iff.mp ((regime l n m u e).zero_free t)

#print axioms regime
#print axioms center_band
#print axioms clear_band

end Halving

end YMCS.Marked.FiniteLevel.Flow
