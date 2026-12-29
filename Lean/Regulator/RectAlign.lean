import RectIsometry
import DeckAlign
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm
variable {a : Rect M N} (g : Translation a)

variable {D : Field (fine l N) → ℝ} {U₀ : Field (fine l M)} {V₀ : Field M}
theorem Translation.turn_bare
    (e : ∀ᶠ y in 𝓝 (0 : Space2 l N),
      D ((g.finer l).roll (Slice.displace l N ((a.finer l).copy U₀) y.ofLp)) =
        D (Slice.displace l N ((a.finer l).copy U₀) y.ofLp)) :
    ∀ᶠ y in 𝓝 (0 : Space2 l N),
      Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (g.permute l y) =
      Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y := by
  filter_upwards [e] with y h
  have u := g.roll_displace ((a.finer l).copy U₀) y.ofLp
  rw [Translation.roll_copy] at u
  have k := g.roll_distance (Slice.displace l N ((a.finer l).copy U₀) y.ofLp) (a.copy V₀)
  rw [g.roll_copy] at k
  unfold Slice.bare
  rw [show (g.permute l y).ofLp = y.ofLp ∘ g.alias l from rfl,u,h,k]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
