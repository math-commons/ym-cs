import DoubleSwap
import DoubleHessian
import RepeatRaw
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

include hp inc deck
theorem Double.critical
    (f : HasFDerivAt (Slice.bare l M τ A V₀ U₀) (0 : Space2 l M →L[ℝ] ℝ) 0)
    (g : DifferentiableAt ℝ (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)) 0) :
    HasFDerivAt (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀))
      (0 : Space2 l N →L[ℝ] ℝ) 0 :=
  (a.chart p hp).critical (a.bare U₀ V₀ inc) deck f g

variable (P : Form (Slice.bare l M τ A V₀ U₀))
  (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))

theorem Double.functional (φ : ℝ → ℝ) (x : Space2 l M) :
    applyReal Q.symm φ (a.diagonalMap l x) = a.diagonalMap l (applyReal P.symm φ x) :=
  functions P.symm Q.symm φ
    ((a.chart p hp).hessian (a.bare U₀ V₀ inc) deck P.symm Q.symm P.second Q.second) x

theorem Double.whiten (t : ℝ) (x : Modes l M) :
    Slice.offset Q t (x ∘ a.slot) = a.diagonalMap l (Slice.offset P t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (a.functional p hp inc deck P Q (fun r => (Real.sqrt r)⁻¹)
    (WithLp.toLp 2 x))

theorem Double.whitened (t : ℝ) (x : Modes l M) :
    Slice.displace l N ((a.finer l).copy U₀) (Slice.offset Q t (x ∘ a.slot)).ofLp =
      (a.finer l).copy (Slice.displace l M U₀ (Slice.offset P t x).ofLp) := by
  rw [a.whiten p hp inc deck P Q]
  exact a.displace _ _

end Repeated

end
end YMCS.Torus.Vacuum.Forest
