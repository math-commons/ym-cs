import LevelStationFinish
/-!
# Nonvanishing for a growing linear source plus analytic local remainders
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
open Slice Forest Comparison.Window Angular
variable {l : ℕ+} {M : Shape} {a b : Free l M → Colour.Triple}
    (U : Blocks (Free l M) α r) (p : Small a b r C η)
    {P : Modes l M → ℂ} {z c : ℂ}
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

theorem part (hr : 0 < r) (p : Small a b r C η)
    (cost : ∀ e, 4 * row U e + 4 * price C η ≤ 1/1048576)
    (eq : ∀ x ∈ balls l M r, YMCS.SignedCover.TiltDisk.rotate z (P x) =
      c + field (source a b) (realIn x) + mass U (realIn x - source a b)) :
    CubeTest.part ν r P z ≠ 0 := by
  refine Weak.original ν (combined U p hr) hr ?_ (fun i => rfl)
    (analytic U p hr c) ?_ ?_ (Complex.exp_ne_zero (c+energy (source a b)))
  · intro i
    rw [total]
    apply cost
  · intro x hx
    exact start U (D:=fun y => YMCS.SignedCover.TiltDisk.rotate z (P y)) (eq x hx)
  · intro x hx
    rw [balls_pi] at hx
    exact finish U p hr c x (by simpa [Set.mem_pi] using hx)

#print axioms part

end Station

end YMCS.Level.PureGuard
