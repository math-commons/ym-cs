import BeamLocate
/-!
# Detecting motion by one fixed date and one drifting date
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

theorem lit_iff (ν : Label → FiniteMeasure Band) :
    Lit ν ↔ 0 < jointHeat ν 1 - floorValue ν := by
  refine ⟨fun h => h.above zero_lt_one,fun h => ?_⟩
  by_contra e
  have t (p : Bool) : heat (ν (p,false)) 1 ≤ (ν (p,false):Measure Band).real still := by
    refine ge_of_tendsto (stationary_edge _) ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with u w
    exact le_of_not_gt (fun v => e ⟨p,(activity _ zero_lt_one w).mp v⟩)
  unfold jointHeat floorValue at h
  linarith [t true,t false]

def Contrast (B : ∀ i, Cube (n i)) (d m : ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop,
    ε ≤ (B i).reading (d i) - (B i).reading (m i*d i)

theorem Window.contrast (h : Window B d m r) (g : PairGrid B d ν) (q : 0 < r) (b : r < 1) :
    Lit ν ↔ Contrast B d m := by
  rw [lit_iff]
  have v := (g.fixed 1 (by decide)).sub (h.stationary g q b)
  simp only [one_mul,Nat.cast_one] at v
  constructor
  · intro p
    obtain ⟨ε,l,u⟩ := exists_between p
    exact ⟨ε,l,v.eventually (le_mem_nhds u)⟩
  rintro ⟨ε,l,k⟩
  exact l.trans_le (ge_of_tendsto v k)

def Five (B : ∀ i, Cube (n i)) (d : ℕ → ℕ) : Prop :=
  ∃ (r : ℝ) (m : ℕ → ℕ), 0 < r ∧ r < 1 ∧ Window B d m r ∧ Contrast B d m

theorem PairGrid.five (g : PairGrid B d ν) : PairTest B d ↔ Five B d := by
  constructor
  · rintro ⟨f,q,j,l,u,h⟩
    exact ⟨q,j,l,u,h,(h.contrast g l u).mp (g.first.mpr f)⟩
  rintro ⟨q,j,l,u,h,v⟩
  exact ⟨g.first.mp ((h.contrast g l u).mpr v),q,j,l,u,h⟩

#print axioms lit_iff
#print axioms Window.contrast
#print axioms PairGrid.five

end Beam
end YMCS.Torus.WilsonLoop.Time
