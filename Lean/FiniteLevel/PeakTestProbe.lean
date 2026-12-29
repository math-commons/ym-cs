import PeakTestCurl
/-!
# Testing the vacuum along a bounded real link direction
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

def testField (E : Axis → Uniform M) (h : ℝ) : Field M :=
  fun e => arc (E e.2 e.1) (h^2)

def Bounded (E : Axis → Uniform M) := ∀ i x, ‖E i x‖ ≤ 1

theorem Bounded.test_moved (p : Bounded E) (hh : 0 < h) (sm : h ≤ 1) :
    Moved 1 (testField E h) (2*h^2) :=
  fun _ => inc_le (p _ _) (abs_of_nonneg (sq_nonneg _)).le (pow_le_one₀ hh.le sm)

theorem Bounded.chart (p : Bounded E) (hh : 0 < h) (sm : h ≤ 1) :
    Chart (testField E h) (3*h) := by
  constructor
  · intro e
    exact (p.test_moved hh sm e).trans (by nlinarith only [hh,sm])
  intro x i j
  have e := Forest.face_change (p.test_moved hh sm) x i j
  rw [show Torus.face (1:Field M) x i j = 1 by simp [Torus.face],op.zero] at e
  linarith only [e,sq_nonneg h]

theorem Bounded.spin_error (p : Bounded E) (h : ℝ) (i : Axis) (x : Site M) :
    ‖spin 1 (testField E h) i x - h^2 • E i x‖ ≤ h^6 := by
  rw [spin,changeLink,Pi.one_apply,inv_one,mul_one,testField]
  exact (sine_arc_error (p i x) (sq_nonneg h)).trans_eq (by ring)

#print axioms Bounded.test_moved
#print axioms Bounded.chart
#print axioms Bounded.spin_error

end YMCS.Peak.Lattice
