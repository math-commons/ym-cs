import TorusMarkFlexible
import TorusMarkCutoff
import TorusMarkVolume
import TorusMarkArray
/-! A uniform error for any order, any second grid, and any upper bound for the phase ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open Real
variable {A B : ℝ}

theorem uniform_error (v : Tails k m α A) (u : 0 < α) (w : 0 ≤ A) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Tall m N →
      (Fintype.card (Site N × Axis):ℝ) ≤ β^4 →
      ∀ B : ℝ, ratio N β k ≤ B → ∀ n : ℕ,
      ∀ f : Field N → ℂ, Continuous f → (∀ U, ‖f U‖ ≤ β^(4*n)) →
        ‖expectation β k f - trim β k (cutoff α A n B β) f‖ ≤ β⁻¹ := by
  filter_upwards [flexible v,eventually_ge_atTop 1] with β l b N h d B t n f p q
  have z : 0 < β := zero_lt_one.trans_le b
  have x := ratio_one_le z.le k N
  have y := x.trans t
  refine (l N h _ (cutoff_nonneg u w n y b) f _ p (by positivity) q).trans ?_
  refine le_trans ?_ (cutoff_price u A n (zero_lt_one.trans_le y) z).le
  have i : 0 ≤ ratio N β k := zero_le_one.trans x
  have j : 0 ≤ price A α (cutoff α A n B β) β := by unfold price; positivity
  gcongr

end YMCS.Marked.Stencil
end
