import DeckWhiten
import DoubleStep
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


variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (inc : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U₀ x.ofLp)) =
        2*A (Slice.displace l M U₀ x.ofLp))
  (deck : ∀ᶠ y in 𝓝 (0 : Space2 l N),
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y)



variable (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))
  (G₀ : Field (fine l N) → ℝ)

include hp in
lemma Double.factors_turn (s : ℝ) (z : Modes l N) (f : Slice.Free l N → ℝ) :
    localFactors s ((a.finer l).copy U₀) (a.copy V₀) (z ∘ flip p) (f ∘ flip p) =
      localFactors s ((a.finer l).copy U₀) (a.copy V₀) z f := by
  have u := a.roll_displace p hp ((a.finer l).copy U₀) z
  rw [Double.roll_copy] at u
  have k := a.roll_kernel (Slice.displace l N ((a.finer l).copy U₀) z) (a.copy V₀) s
  rw [a.roll_copy] at k
  unfold localFactors
  rw [u,k]
  exact congrArg₂ (· * ·) (congrArg (_ * ·) ((a.freeTurn p hp).prod_comp
    (fun i => Angular.weight (z i)))) ((a.freeTurn p hp).prod_comp f)

include hp deck in
theorem Double.turn_packet (t R : ℝ) (x : Modes l N)
    (h : G₀ ((a.finer l).roll (Comparison.displaced Q t x)) =
      G₀ (Comparison.displaced Q t x)) :
    physicalPacket Q G₀ t R (x ∘ flip p) = physicalPacket Q G₀ t R x := by
  have w := a.turn_displaced p hp deck Q t x
  unfold physicalPacket packet
  rw [show Slice.displace l N ((a.finer l).copy U₀)
    (Slice.offset Q t (x ∘ flip p)).ofLp = _ from w,h,a.turn_offset p hp deck Q]
  exact congrArg (_ * ·) (a.factors_turn p hp (heat τ t)
    (Slice.offset Q t x).ofLp (cancelGaussian x))

include hp in
theorem Double.turn_bare
    (e : ∀ᶠ y in 𝓝 (0 : Space2 l N),
      D ((a.finer l).roll (Slice.displace l N ((a.finer l).copy U₀) y.ofLp)) =
        D (Slice.displace l N ((a.finer l).copy U₀) y.ofLp)) :
    ∀ᶠ y in 𝓝 (0 : Space2 l N),
      Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
      Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y := by
  filter_upwards [e] with y h
  have u := a.roll_displace p hp ((a.finer l).copy U₀) y.ofLp
  rw [Double.roll_copy] at u
  have k := a.roll_distance (Slice.displace l N ((a.finer l).copy U₀) y.ofLp) (a.copy V₀)
  rw [a.roll_copy] at k
  unfold Slice.bare
  rw [show (exchange p y).ofLp = y.ofLp ∘ flip p from rfl,u,h,k]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
