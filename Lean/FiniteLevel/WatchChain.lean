import WatchProject
/-!
# Moving all gauge averages to one seam in a weighted circle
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

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}
variable {Q : X × G → Matrix I J ℂ} {u v : X → ℂ}

variable [μ.IsHaarMeasure] [ν.IsHaarMeasure]
variable (a : Continuous Q) (c : Covariant (up X G) Q)
include a c

omit [SecondCountableTopology X]
variable [DecidableEq I]

lemma chain (l : Continuous u) {f : Fin n → X → ℂ} (h : ∀ i, Continuous (f i)) :
    observed μ ν Q u * rprod (fun i => observed μ ν Q (f i)) =
      observed μ ν Q u * rprod (fun i => sliceStep μ ν Q (f i) 1) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [rprod_snoc,rprod_snoc (fun i : Fin (n+1) => sliceStep μ ν Q (f i) 1),
      ih (h (Fin.last n)) (f:=fun i => f i.castSucc) (fun i => h i.castSucc),
      ← Matrix.mul_assoc,double μ ν a c l (h _),Matrix.mul_assoc]

lemma cycle {f : Fin (n+1) → X → ℂ} (h : ∀ i, Continuous (f i)) :
    wheel (fun i => observed μ ν Q (f i)) =
    ∫ g, sliceStep μ ν Q (f 0) g *
      rprod (fun i : Fin n => sliceStep μ ν Q (f i.succ) 1) ∂ν := by
  rw [wheel,chain μ ν a c (h 0) (f:=fun i => f i.succ) (fun i => h i.succ),
    observed,right _ _ (step_cont μ ν a (h 0))]

#print axioms chain
#print axioms cycle

end Watch
end YMCS.Torus.WilsonLoop.Time
