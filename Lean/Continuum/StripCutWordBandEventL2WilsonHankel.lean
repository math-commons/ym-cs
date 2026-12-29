import StripCutWordBandEventL2WilsonTransfer
import StripCutWordBandEventL2WilsonRectangle
/-! The loop problem is a scalar Hankel moment problem. The entry at (i,j) is the ordinary trace moment of order i+j. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

def scalar (L : C(Links N,SU)) : C(Links N,Interval) :=
  ⟨coord ∘ L,coord_cont.comp L.continuous⟩

def traceTest (L : C(Links N,SU)) (j : ℕ) := (powers j).comp (scalar L)

lemma trace_eval (L : C(Links N,SU)) (j : ℕ) (u : Links N) :
    traceTest L j u = halfTrace (L u) ^ j := rfl

lemma hankel (μ₀ : Measure (Links N)) (L : C(Links N,SU)) (i j : ℕ) :
    gram (traceTest L) μ₀ i j = ∫ u, halfTrace (L u) ^ (i+j) ∂μ₀ := by
  simp only [gram,trace_eval,pow_add]

theorem loop_limit (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : C(Links N,SU)}
    (h : Based x L) :
    seen μ₀ ν₀ L ≤ c ↔ ∀ F d, table (traceTest L) μ₀ ν₀ F d ≤ c := by
  rw [← coord_seen e L.continuous.measurable h]
  have a := (e.valid.project (scalar L).continuous.measurable).1
  letI := a.prob
  change value (μ₀.map (scalar L)) (ν₀.map (scalar L)) ≤ c ↔ _
  rw [table_limit a power_near]
  simp_rw [table_pull e.valid (scalar L) powers]
  rfl

theorem loop_witness (e : Reynolds N μ₀ ν₀) {x : Plane.Base N} {L : C(Links N,SU)}
    (h : Based x L) :
    c < seen μ₀ ν₀ L ↔ ∃ F d, c < table (traceTest L) μ₀ ν₀ F d := by
  simpa only [not_le,not_forall] using not_congr (loop_limit (L:=L) (c:=c) e h)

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
