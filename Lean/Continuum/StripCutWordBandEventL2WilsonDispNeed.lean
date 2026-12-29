import StripCutWordBandEventL2WilsonDispCap
/-! At every sufficiently fine interacting cutoff, nontriviality requires concentration for some thin unsmeared strip. The strip can be selected deterministically from the spatial law. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def perimeterSize (α : ℕ → ℝ) (R : ℝ) (P Q : ℕ → ℝ) (i t : ℕ) :=
  2 * ticksAt α R (P i) t + 2 * ticksAt α R (Q i) t

def stripLaw (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (t : ℕ)
    (x : Plane.Base (spatialShape α R l t)) (a : Fin 2) (d : ℕ) :=
  (spatialLaw g k α R l 0 t).map (stripLoop x a d)

def Concentrates (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (B p : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ x o d,
    ticksAt α R (Z i) (ψ t) ≤ d ∧ d ≤ 2 * ticksAt α R (Z i) (ψ t) ∧
    p ≤ (stripLaw g k α R (L (φ a)) (ψ t) x o d).real
      (cap (perimeterSize α R P Q i (ψ t)) B)

theorem need (w : Scales α R g L ψ φ) {p : ℝ} (b : 0 < M)
    (h : Retention g k α R L P Q Z ψ φ i M p) :
    Concentrates g k α R L P Q Z ψ φ i (32*M) (p/2) := by
  filter_upwards [h,fits_rim w P Q i] with a y z
  filter_upwards [y,z] with t q u
  let E := rim α R L P Q ψ φ i a t
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  have j : E.Nonempty := by
    apply Finset.card_pos.mp
    rw [show E.card = _ from u.2]
    have := positive_ticks α R (P i) (ψ t)
    omega
  obtain ⟨x,o,d,c,l,f⟩ := strip_mass (μ₀:=μ) (ticksAt α R (Z i) (ψ t)) j b
  refine ⟨x,o,d,c,l,?_⟩
  have m : E.card = perimeterSize α R P Q i (ψ t) := u.2
  rw [m] at f
  rw [stripLaw,Measure.real,Measure.map_apply (strip_cont x o d).measurable (cap_meas _ _)]
  exact (div_le_div_of_nonneg_right q (by norm_num : (0:ℝ) ≤ 2)).trans f

theorem necessary (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (h : Excited A) :
    ∃ i B p, 0 < B ∧ 0 < p ∧ Concentrates g k α R L P Q Z ψ φ i B p := by
  obtain ⟨i,M,p,j,q,e⟩ := required_mass w b h
  exact ⟨i,32*M,p/2,by positivity,half_pos q,need w j e⟩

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
