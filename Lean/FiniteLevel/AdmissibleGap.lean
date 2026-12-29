import SignalThermal
/-!
# A single admissible signed regulator for the thermal and nonstationarity tests
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut
variable {l n : ℕ} {d : ℝ} {c : Free.Span}

open SingleCut
variable {B : Schedule} {r : ℕ}

/-- Both inequalities must hold on the same unbounded set of refinements.
The two positive margins can depend on the fixed level and rank. -/
def Thermal (B : Schedule) (l r : ℕ) :=
  Even B.H ∧ ∃ A E : ℝ, A < log ((r:ℝ)+1/8) ∧ E < cellBudget r ∧
    ∃ᶠ j in atTop, multiplicityLog (logs B l j) ≤ A ∧ timeLoss (logs B l j) 4 4 ≤ E

theorem Thermal.square (h : Thermal B l r) : B.SquareTest l r := by
  obtain ⟨a,A,E,p,q,w⟩ := h
  have m := pass_upper (multiplicity_limit B a l) p
  have n := pass_upper (drop_limit B a l) q
  apply dyadic_square
  apply (w.and_eventually (m.and n)).mono
  intro i v
  obtain ⟨⟨b,d⟩,x,y⟩ := v
  refine ⟨?_,y d⟩
  exact (Real.exp_le_exp.mpr (x b)).trans_eq (Real.exp_log (by positivity))

theorem Thermal.scalar (h : Thermal B l r) (p : 0 < r) : ThermalBound.Scalar l r :=
  h.square.scalar p

theorem Thermal.plane (h : Thermal B l r) (p : 0 < r) : Constructed l :=
  h.square.plane p

theorem Thermal.gap (h : Thermal B l r) (p : 0 < r) (v : Signal l c) :
    GapAt l r := h.square.gap p (signal_iff.mp v)

theorem one_level (h : Thermal B l (2*l)) (p : 0 < l) (v : Signal l c) :
    GapAt l (2*l) := h.gap (by positivity) v

theorem existence (h : ∃ (k : ℕ) (B : Schedule) (c : Free.Span),
    0 < k ∧ Thermal B k (2*k) ∧ Signal k c) :
    ∃ k : ℕ, 0 < k ∧ GapAt k (2*k) := by
  obtain ⟨k,_,_,p,t,v⟩ := h
  exact ⟨k,p,one_level t p v⟩

end CapSignal

#print axioms CapSignal.Thermal.square
#print axioms CapSignal.Thermal.scalar
#print axioms CapSignal.Thermal.plane
#print axioms CapSignal.Thermal.gap
#print axioms CapSignal.one_level
#print axioms CapSignal.existence

end FiveBox
end YMCS.Marked.FiniteLevel
