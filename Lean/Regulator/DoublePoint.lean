import DoubleValue
import DoubleScalar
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


variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))
  (F₀ : Field (fine l M) → ℝ) (G₀ : Field (fine l N) → ℝ)
  {b μ : ℝ} (height : Tall m M)

def Enters (P : Form (Slice.bare l M τ A V₀ U₀)) (t R ε : ℝ) :=
  ∀ x ∈ Gibbs.box (Slice.Free l M) R, ∃ v : Space (fine l M), ∃ g : Frames (fine l M),
    ‖v‖ ≤ ε ∧ Comparison.displaced P t x = rotate g (lift v)

include hp inc deck in
theorem Double.point (ht : 0 < t) (r : 0 < R) (ent : Enters P t R ε)
    (f : ∀ Z, 0 ≤ F₀ Z) (g : ∀ Z, 0 ≤ G₀ Z)
    {x : Modes l M} (hx : x ∈ Gibbs.box (Slice.Free l M) R)
    (u : 0 < physicalPacket P F₀ t R x)
    (v : 0 < physicalPacket Q G₀ t R (x ∘ a.slot)) :
    let low := physicalPacket P F₀ t R x
    let high := Gibbs.folded a.slot (physicalPacket Q G₀ t R) x
    0 < low ∧ 0 < high ∧ ∃ Y Z, Circle (a.finer l) ε Y Z ∧
      log low - log high = log (F₀ Y) - log (G₀ Z)/2 +
        (log (stationaryFactor volume P t R) - log (stationaryFactor volume Q t R)/2) := by
  obtain ⟨l,y⟩ := packet_parts P F₀ ht r f u
  have j := (packet_parts Q G₀ ht r g v).1
  unfold Comparison.displaced at j
  rw [a.whitened p hp inc deck P Q] at j
  have z := a.entry (heat τ t) U₀ V₀ (Slice.offset P t x).ofLp (cancelGaussian x)
    F₀ G₀ (stationary_pos P volume ht r) (stationary_pos Q volume ht r) l j y (ent _ hx)
  dsimp only [Gibbs.folded,physicalPacket]
  rw [show Gibbs.pull a.slot x = x ∘ a.slot from rfl,
    a.whiten p hp inc deck P Q]
  exact z

end Repeated

end
end YMCS.Torus.Vacuum.Forest
