import StripCutWordBandEventL2WilsonDispThin
import StripCutWordBandEventL2WilsonDispSurvival
/-! A low-dispersion event of positive probability forces one ordinary thin rectangle to carry at least half this probability near the identity. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

open Rectangle

def cap (n : ℕ) (B : ℝ) := {A : SU | (n:ℝ)*(1-halfTrace A) ≤ B}

lemma cap_meas (n : ℕ) (B : ℝ) : MeasurableSet (cap n B) :=
  measurableSet_le (continuous_const.mul (continuous_const.sub continuous_half)).measurable
    measurable_const

def stripLoop (x : Plane.Base N) (a : Fin 2) (d : ℕ) (X : Links N) :=
  if a = 0 then loop X x 1 d else loop X x d 1

lemma strip_cont (x : Plane.Base N) (a : Fin 2) (d : ℕ) : Continuous (stripLoop x a d) := by
  by_cases q : a = 0
  · rw [show stripLoop x a d = fun X => loop X x 1 d from funext fun _ => if_pos q]
    exact loop_cont _ _ _
  rw [show stripLoop x a d = fun X => loop X x d 1 from funext fun _ => if_neg q]
  exact loop_cont _ _ _

lemma aligned_eq (r : ℕ) (e : Plane.Edge N) (i j : Fin (r+1)) (n : ℕ) (M : ℝ) :
    aligned r e i j n M =
    (stripLoop (Rectangle.start e.1 (Rectangle.across e.2) j.val) e.2 (j.val+i.val)) ⁻¹'
      cap n (32*M) := by
  ext X
  simp only [aligned,Set.mem_setOf_eq,deficit_thin,thin_loop,Set.mem_preimage,cap,stripLoop]
  split <;> rfl

theorem strip_mass (r : ℕ) (u : E.Nonempty) (p : 0 < M) :
    ∃ (x : Plane.Base N) (a : Fin 2) (d : ℕ), r ≤ d ∧ d ≤ 2*r ∧
    μ₀.real (below r E M)/2 ≤ μ₀.real (stripLoop x a d ⁻¹' cap E.card (32*M)) := by
  obtain ⟨e,_,i,j,h,y,q⟩ := alignment (μ₀:=μ₀) r u p
  rw [aligned_eq] at q
  exact ⟨_,e.2,j.val+i.val,by omega,by omega,q⟩

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
