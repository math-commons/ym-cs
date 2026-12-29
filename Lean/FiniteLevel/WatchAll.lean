import WatchMoments
/-!
# Uniform decoupling from arbitrary bounded observables of each spatial slice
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
open YMCS.Marked.FiniteLevel.Flow.Physical

variable (x : Base N) {c D R : ℝ} {w : ℂ}

def alphabet (U : Fin (n+1) → Plane.Links N → ℂ)
    (a : ∀ i, Continuous (U i)) (v : ∀ i X, ‖U i X‖ ≤ 1) :
    Choices (Plane.Links N) (Fin (n+1) × Bool) where
  fn i X := if i.2 then conj (U i.1 X) else U i.1 X
  cont i := by split; exact (a _).star; exact a _
  size i X := by split; simpa using v i.1 X; exact v _ _
  close i := by
    obtain ⟨i,b⟩ := i
    refine ⟨(i,!b),?_⟩
    cases b <;> funext X <;> simp

def spatial (U : Fin (n+1) → Plane.Links N → ℂ) (A : Field N) :=
  ∏ i, U i (Plane.links e A i)

def jointMoment (β : ℝ) (k m : ℕ) (U : Fin (n+1) → Plane.Links N → ℂ) :=
  (∫ s, density β k s.1 * (spatial e U s.1 * (Pulse.score e x β s:ℂ)^m)
    ∂lawSample N) / Z N β k

def jointTransform (β : ℝ) (k : ℕ) (U : Fin (n+1) → Plane.Links N → ℂ) (z : ℂ) :=
  (∫ s, density β k s.1 * (spatial e U s.1 * Complex.exp (z * Pulse.score e x β s))
    ∂lawSample N) / Z N β k

theorem uniform (k : ℕ) (r : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Shape} {n : ℕ} (e : (N 2).val = n+1) (x : Base N) {β : ℝ},
      EvenBox N → 4 ≤ β → R^2 ≤ β → 4*(k:ℝ)^2*R^2 ≤ β → Real.log β ≤ LocalDet.BulkFree.volume N →
      ∀ U : Fin (n+1) → Plane.Links N → ℂ, (∀ i, Continuous (U i)) → (∀ i X, ‖U i X‖ ≤ 1) →
      (∀ z : ℂ, ‖z‖ ≤ R → ‖jointTransform e x β k U z -
         expectation β k (spatial e U) * Bell.gaussian 4 z‖ ≤ C/β) ∧
      (∀ m : ℕ, ‖jointMoment e x β k m U -
         expectation β k (spatial e U) * Bell.wickMoment 4 m‖ ≤ m.factorial * (C/β) / R^m) := by
  obtain ⟨D,p⟩ := prices (c:=1) zero_lt_one
  refine ⟨diskCost k (Mirror.fee k D) R,by unfold diskCost faceCost amp;positivity,?_⟩
  intro N n e x β d b a q h U g v
  let B := alphabet U g v
  let f (i : Fin (n+1)) := (i,false)
  have y := Mirror.fund p k h
  exact ⟨fun _ z => disk e B f x d p b y r a q z,moments e B f x d p b y r a q⟩

#print axioms uniform

end Watch
end YMCS.Torus.WilsonLoop.Time
