import StripCutWordBandLate
import StripCutWordBandTiny
/-! Read both the curvature and the decay inequality from the shifted boxes. Only three entries are used for any fixed integer offset. -/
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

def lateValue (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r : ℕ) (q : ℝ) (a t : ℕ) :=
  let f := fun x y => late g k U H ψ φ i r x y a t
  f 1 2 - f 0 3 - q*(f 2 1 - f 1 2)

def bend (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r a t : ℕ) :=
  let f := fun x y => late g k U H ψ φ i r x y a t
  f 2 1 + f 0 3 - 2*f 1 2

lemma Late.defect (v : Late g k U H₀ ψ φ A ι) (i r : ℕ) (q : ℝ) :
    Nested (lateValue g k U H₀ ψ φ i r q)
      (step A.data (ι i) (r+2)-q*step A.data (ι i) (r+1)) := by
  have a := ((v i r 1 2 rfl).sub (v i r 0 3 rfl)).sub
    (((v i r 2 1 rfl).sub (v i r 1 2 rfl)).scale q)
  convert a using 1
  · rfl
  unfold Mixed.step
  push_cast
  ring_nf

lemma Late.bend (v : Late g k U H₀ ψ φ A ι) (i r : ℕ) :
    Nested (Band.bend g k U H₀ ψ φ i r)
      (step A.data (ι i) (r+1)-step A.data (ι i) (r+2)) := by
  have a := ((v i r 2 1 rfl).sub ((v i r 0 3 rfl).scale (-1))).sub
    ((v i r 1 2 rfl).scale 2)
  simp only [neg_one_mul,sub_neg_eq_add] at a
  convert a using 1
  · rfl
  unfold Mixed.step
  push_cast
  ring_nf

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
