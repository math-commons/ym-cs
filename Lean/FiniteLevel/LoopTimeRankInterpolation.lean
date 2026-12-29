import LoopTimeRankRead
/-!
# Uniform weighted interpolation from the three-strip estimate to every physical time sample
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

variable (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)
variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω) (W : Fin m → Chain u)

include e b law

lemma ready : ∀ᶠ i in (u : Filter Index), Fits C i W l := by
  have h (j : Fin m) : ∀ᶠ i in (u : Filter Index),
      ∀ d : ℤ, 0 ≤ d → d ≤ 1+((i.1:ℤ)+2)*Bath.step i.2 →
        Corridor.Safe (Corridor.tr d ((W j).fn C l i)) := by
    obtain ⟨_,_,q⟩ := Swap.long_bound e b law (W j).final
    exact (q (W j) rfl).mono fun _ a d p y => (a d p y).1
  exact eventually_all.mpr h

include A in
theorem interpolate {Z : Index → Fin m → ℂ} {z : Fin m → ℂ}
    (h : Tendsto Z (u : Filter Index) (𝓝 z)) (t : ∀ᶠ i in (u : Filter Index),
        wideForm C l W i (Z i) ≤ 1 * Real.exp (-(μ/2))^(2*i.1)) :
    ∃ D : ℝ, ∀ j : ℕ,
      ‖(A.flow e law).T (j+1/3) (∑ i, z i • ω (W i))‖^2 ≤
        D * Real.exp (-(μ/2))^(2*j) := by
  let M := ‖(A.flow e law).T ((0:ℕ)+1/3) (∑ i, z i • ω (W i))‖^2
  have y := (even_limit e b law A W h 0).eventually_lt_const (lt_add_one M)
  refine ⟨max (M+1) 1,fun j => le_of_tendsto (even_limit e b law A W h j) ?_⟩
  filter_upwards [t,y,ready e b law W,law.timed.grows.thermal,
    b.larger.eventually (eventually_gt_atTop j)] with i c d p q k
  change j < i.1 at k
  rw [← wide C l i W (by omega) (Z i)] at c
  exact weighted_maximum (values C l i W (Z i)) (Real.exp_pos _)
    (d.le.trans (le_max_left _ _))
    (c.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (tilt C l i W q p (Z i) _) (2*j) (by omega)

end Rank
end Mixed

#print axioms Mixed.Rank.ready
#print axioms Mixed.Rank.interpolate

end YMCS.Torus.WilsonLoop.Time
