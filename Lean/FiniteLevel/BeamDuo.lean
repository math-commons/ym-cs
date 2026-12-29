import BeamBlend
/-!
# The weighted sum detects either active spin and controls both spectral cutoffs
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

def Lit (ν : Label → FiniteMeasure Band) :=
  ∃ p : Bool, 0 < (ν (p,false) : Measure Band) active

def second (ν : Label → FiniteMeasure Band) (j : ℕ) :=
  2*curv (ν (true,false)) j + 3*curv (ν (false,false)) j

lemma curv_nonneg (μ : FiniteMeasure Band) (j : ℕ) : 0 ≤ curv μ j := by
  rw [curv_eq]
  exact integral_nonneg (weight_pos _)

theorem Lit.positive (u : Lit ν) (j : ℕ) : 0 < second ν j := by
  unfold second
  obtain ⟨p,h⟩ := u
  cases p
  · linarith [curv_pos h j,curv_nonneg (ν (true,false)) j]
  linarith [curv_pos h j,curv_nonneg (ν (false,false)) j]

def PairGrid (B : ∀ i, Cube (n i)) (d : ℕ → ℕ) (ν : Label → FiniteMeasure Band) :=
  ∀ p : Bool, OnGrid (n:=n) (fun i => (B i).pick (p,false)) d (ν (p,false))

theorem PairGrid.limit (g : PairGrid B d ν) (j : ℕ) :
    Tendsto (fun i => bend (B i).reading (d i) (j+1)) atTop (𝓝 (second ν j)) := by
  refine (((g true).limit j).const_mul 2 |>.add (((g false).limit j).const_mul 3)).congr
    (fun i => ?_)
  exact ((B i).bend (d i) (j+1)).symm

structure Window (B : ∀ i, Cube (n i)) (d m : ℕ → ℕ) (r : ℝ) : Prop where
  grows : Tendsto m atTop atTop
  fits : ∀ᶠ i in atTop, (m i+3)*d i ≤ n i
  ratio : ∀ᶠ i in atTop, bend (B i).reading (d i) (m i+1) ≤ r*bend (B i).reading (d i) (m i)

theorem Window.cut (h : Window B d m r) (g : PairGrid B d ν) (q : 0 < r) (b : r < 1)
    (p : Bool) : Cut (ν (p,false)) r := by
  refine curvature (K:=120*r) q.le b (fun j => ?_)
  have v : second ν j ≤ 120*r^(j+1) := by
    refine le_of_tendsto (g.limit j) ?_
    filter_upwards [h.grows.eventually (eventually_ge_atTop (j+1)),h.fits,h.ratio] with i e k l
    exact (B i).propagate q k l (j+1) e
  change curv (ν (p,false)) j ≤ _
  rw [pow_succ] at v
  unfold second at v
  cases p <;> linarith [curv_nonneg (ν (true,false)) j,curv_nonneg (ν (false,false)) j]

#print axioms Lit.positive
#print axioms PairGrid.limit
#print axioms Window.cut

end Beam
end YMCS.Torus.WilsonLoop.Time
