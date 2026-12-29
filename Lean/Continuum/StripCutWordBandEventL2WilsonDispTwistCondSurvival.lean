import StripCutWordBandEventL2WilsonDispTwistCondRank
/-! Any failure of the scalar conclusion forces a persistent strip response, even in the fixed sector. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {C₀ : ℕ → Law}

def Survives (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ (o : Fin 2) (d : ℕ), 2*d ≤ 3*ticksAt α R (Z i) (ψ t) →
    8*c^2 ≤ (probeLaw g k α R L ψ φ a t o d).real
      (cap (edgeScale α R P Q i (ψ t) o) (-16*Real.log (8*c^2)))

theorem survives (w : Scales α R g L ψ φ)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (h : ¬ ScalarSpace A₀) :
    ∃ i c, 0 < c ∧ Survives g k α R L P Q Z ψ φ i c := by
  have r : ¬ Flat g k α R L P Q Z ψ φ := mt (scalar_of_flat w d) h
  simp only [Flat,not_forall,not_frequently,not_lt] at r
  obtain ⟨i,ε,p,e⟩ := r
  refine ⟨i,√ε/4,by positivity,?_⟩
  filter_upwards [e,residual_le w k P Q Z i,Spatial.fixed w k P Q Z i] with a j l z
  filter_upwards [j,l,z] with t b q f
  intro o n y
  haveI := probe_probability w k a t o n
  apply profile_cap (by positivity)
  refine le_trans ?_ ((b.trans q).trans (f o n y))
  rw [div_pow,Real.sq_sqrt p.le]
  exact le_of_eq (by ring)

end Conditional

end Twist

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
