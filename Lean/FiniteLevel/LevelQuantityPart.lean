import LevelQuantityOriginal
/-!
# Conditioned product estimate about a prescribed complex stationary point
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Weak

open Station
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

theorem pivot (hr : 0 < r) (p : Small a b r C η)
    (cost : ∀ e, 4 * row U e + 4 * price C η ≤ 1/1048576)
    (eq : ∀ x ∈ balls l M r, YMCS.SignedCover.TiltDisk.rotate z (P x) =
      c + field (source a b) (realIn x) + mass U (realIn x - source a b)) :
    ∃ Q, Within (2*Fintype.card (Free l M)) Q ∧
      CubeTest.part ν r P z = Complex.exp (c+energy (source a b))*Q := by
  refine Quantity.original ν (combined U p hr) hr ?_ (fun i => rfl)
    (analytic U p hr c) ?_ ?_
  · intro i
    rw [Station.total]
    apply cost
  · intro x hx
    exact start U (D:=fun y => YMCS.SignedCover.TiltDisk.rotate z (P y)) (eq x hx)
  · intro x hx
    rw [balls_pi] at hx
    exact finish U p hr c x (by simpa [Set.mem_pi] using hx)

#print axioms pivot

end Quantity

end YMCS.Level.PureGuard
