import StripCutWordBandReadout
/-! The two full differences bounding the microscopic derivative converge at every fixed even delay. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

lemma Late.difference (v : Late g k U H₀ ψ φ A ι) (i r x y : ℕ) (h : x+y=2) :
    Nested (Band.difference g k U H₀ ψ φ i r x y)
      (step A.data (ι i) (2*r+y)) := by
  have a := (v i (2*r) (x+1) y (by omega)).sub (v i (2*r) x (y+1) (by omega))
  convert a using 1
  · rfl
  unfold Mixed.step
  push_cast
  ring_nf

lemma Late.behind (v : Late g k U H₀ ψ φ A ι) (i r : ℕ) :
    Nested (Band.difference g k U H₀ ψ φ i r 2 0)
      (step A.data (ι i) (2*r)) :=
  v.difference i r 2 0 rfl

lemma Late.ahead (v : Late g k U H₀ ψ φ A ι) (i r : ℕ) :
    Nested (Band.difference g k U H₀ ψ φ i r 1 1)
      (step A.data (ι i) (2*r+1)) :=
  v.difference i r 1 1 rfl

lemma Late.smooth (v : Late g k U H₀ ψ φ A ι) (i r : ℕ) :
    Nested (fun a t => Band.difference g k U H₀ ψ φ i r 2 0 a t -
      Band.difference g k U H₀ ψ φ i r 1 1 a t)
      (step A.data (ι i) (2*r) - step A.data (ι i) (2*r+1)) :=
  (v.behind i r).sub (v.ahead i r)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
