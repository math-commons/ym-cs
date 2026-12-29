import BeamCompare
/-!
# A single fixed reading and four late readings characterize the charged gap and signal
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

lemma Contrast.along (h : Contrast B d m) (l : StrictMono φ) :
    Contrast (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) (m ∘ φ) := by
  obtain ⟨ε,c,v⟩ := h
  exact ⟨ε,c,l.tendsto_atTop.eventually v⟩

theorem Joint.five (z : Joint B a φ ν) (p : ∀ i, 0 < a i) (b : Tendsto a atTop (𝓝 0))
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop) :
    Signal ν ↔ Five (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) :=
  (z.six p b u w).trans (z.pairGrid p u w).five

theorem Joint.decay (z : Joint B a φ ν) (p : ∀ i, 0 < a i)
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop)
    (h : Window B d m r) (l : Contrast B d m) (q : 0 < r) (b : r < 1) :
    Tendsto (fun i => (B (φ i)).reading (m (φ i)*d (φ i))) atTop (𝓝 (floorValue ν)) ∧
    ∀ t : ℝ, 0 < t → 0 < jointHeat ν t - floorValue ν ∧
      jointHeat ν t - floorValue ν ≤ 2*r^t := by
  have g := z.pairGrid p u w
  have y := h.along z.increasing
  have a1 := (y.contrast g q b).mpr (l.along z.increasing)
  refine ⟨y.stationary g q b,fun t v => ⟨a1.above v,?_⟩⟩
  have k (x : Bool) := (y.cut g q b x).decay q.le v
  have f := congrArg (fun x => x*r^t) z.forward
  unfold jointHeat floorValue
  linarith only [k true,k false,f]

#print axioms Joint.five
#print axioms Joint.decay

end Beam
end YMCS.Torus.WilsonLoop.Time
