import LoopTimeChargeFrozen
/-!
# Finite-level SU(2) transfer forms at a single charged site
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

def tested (β : ℝ) (j k n : ℕ) (f : Line N → ℂ) (r : Line N) :=
  ∫ x, ∫ a, ∫ v, f (closing a v) *
    (kernel (Bridge.rotate src dst) (bond β j) x (twist r⁻¹ (follow a v) v) * frozen β j k x v)
    ∂(iid (upright N) (n+1)) ∂(upright N) ∂(iid (sides N) (n+1))

lemma right_invariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ν.IsMulRightInvariant := by
  constructor
  intro g
  have h : MeasurePreserving (fun x => g⁻¹*x*g) ν ν := by
    refine preserve (by fun_prop) (by simp) (fun x y => ?_) (fun x => ⟨g*x*g⁻¹,?_⟩)
    · simp [mul_assoc]
    · simp [mul_assoc]
  simpa only [Function.comp_def,← mul_assoc,mul_inv_cancel,one_mul] using
    ((measurePreserving_mul_left ν g).comp h).map_eq

theorem test_form (p : 0 ≤ β) (j k : ℕ) {f : Line N → ℂ}
    (l : PositiveType f) (x : Base N)
    (w : ∀ t g, Complex.exp ((m:ℂ) * (↑(n+1 : ℕ)) * angle t) * f g =
      f ((pin x t)^(n+1)*g)) :
    Admits (2*k) m n (fun t => tested β j k n f (pin x t)) := by
  obtain ⟨J,t,d,F,z,h,v,b⟩ := copies (modes (placed x)) (occupancy x) k
  obtain ⟨I,i,φ,u,a⟩ := bond_expansion (E:=Edge N) p j
  let ρ (g : Line N) := F (turn (colour g⁻¹))
  have r : Rotation (Line N) J ρ := h.rotation rotation_fock
  have y (s : ℝ) : ρ (pin x s)⁻¹ = energy z (angle s) := by
    unfold ρ
    rw [inv_inv,pin_colour,turn_energy]
    refine Eq.trans ?_ (b (angle s))
    apply congrArg F
    congr 1
    exact Subsingleton.elim _ _
  let A := model p j h
  haveI := right_invariant (upright N)
  have result := admit (sides N) (upright N) r (rotate_continuous src dst)
    (Bridge.rotate_mul _ _) (bond_rotate _ _ β j) a u A.m A.positive
    l (bond_continuous β j) (pin x) w v y
  simpa only [tested,ρ,A,frozen_spin] using result

end Charge

#print axioms Charge.right_invariant
#print axioms Charge.test_form

end YMCS.Torus.WilsonLoop.Time
