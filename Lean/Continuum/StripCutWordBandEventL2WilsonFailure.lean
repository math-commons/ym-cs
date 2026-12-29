import StripCutWordBandEventL2WilsonLower
/-! An actual failure of the proposed gap always has a slow exponential witness in the positive tail of one fixed label. This produces a converse to the rare-path criterion. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def Slow (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∃ i l b, exp (-m) < l ∧ 0 < b ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    b*l^(2*r) ≤ fraction (pathSlope g k α R L P Q Z ψ φ i r a t) (b*l^(2*r))

theorem slow_tail (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (u : ∀ s, T s (origin A 0) = origin A 0) (p : 0 < m₀) (h : ¬ Gap A m₀) :
    Slow g k α R L P Q Z ψ φ m₀ := by
  obtain ⟨i,l,b,y,q,d⟩ := lower_rate w v u p h
  have z := (exp_pos _).trans y
  refine ⟨i,l,b/2,y,half_pos q,fun r => ?_⟩
  filter_upwards [d r,path_mean w k P Q Z i r,path_bounded w k P Q Z i r] with a x j c
  filter_upwards [x,j,c] with t e f m
  rw [show b/2*l^(2*r) = b*l^(2*r)/2 by ring]
  exact frequent (by positivity) m (e.trans_eq f)

lemma no_slow (h : PathCaps g k α R L P Q Z ψ φ m₀) :
    ¬ Slow g k α R L P Q Z ψ φ m₀ := by
  rintro ⟨i,l,b,y,q,d⟩
  obtain ⟨r,z⟩ := pick_delay y q 1
  have p := pow_pos (exp_pos (-m₀)) (2*r)
  obtain ⟨a,j,t⟩ := ((d r).and (h i r _ p)).exists
  obtain ⟨n,x,e⟩ := (j.and t).exists
  have w : 0 < b*l^(2*r) := by linarith only [p,z]
  obtain ⟨s,m⟩ := fraction_pick (w.trans_le x)
  linarith only [m,e s,z]

theorem failure_iff (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (u : ∀ s, T s (origin A 0) = origin A 0)
    (b : Tests g k (ribbon α R L P Q Z) ψ φ A) (p : 0 < m₀) :
    ¬ Gap A m₀ ↔ Slow g k α R L P Q Z ψ φ m₀ :=
  ⟨slow_tail w v u p,fun s h => no_slow (trace_path w (gap_trace w b p h)) s⟩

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
