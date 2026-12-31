import JetShadeBalance
/-!
# The two imaginary-field estimates on the genuine signed layer
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
/-- The one-mark and connected imaginary parts are each priced at
one inverse power of the scale parameter below the complex bound.
Prices are taken modulo constants on every subsequent stationary arc. -/
structure OddState {r : Rule p} {X : Locations 2} {z : ℝ} (d : State r X z Y β) : Prop where
  one : ∀ i, Runs p r.a Y β X i (oddPart (d.φ i)) (r.oddLeaf z β)
  two : Runs p r.a Y β X 0 (oddPart d.ψ) (r.oddBond z β)

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
lemma test (i : Fin 2) : (w.step d).TestField i (d.φ i) (r.leaf z w.β) :=
  ⟨d.regular i,r.leaf_pos w.hz w.start,(d.marks i).here (r.threshold_floor.trans w.start)⟩

lemma imaginary_test (h : OddState d) (i : Fin 2) :
    (w.step d).TestField i (oddPart (d.φ i)) (r.oddLeaf z w.β) :=
  (w.test d i).odd (r.oddLeaf_pos w.hz w.prev.pos)
    ((h.one i).here (r.threshold_floor.trans w.start))

theorem pair (h : OddState d) :
    Rated p (address w.M X 0) (oddPart (w.step d).covariance) w.shadow ∧
    |((w.step d).value).im| ≤ (w.step d).directCost (r.leaf z w.β) (r.oddLeaf z w.β) := by
  have u := (w.step d).complex_bill (w.test d 0) (w.test d 1)
    (w.imaginary_test d h 0) (w.imaginary_test d h 1)
  have a : (w.step d).home = address w.M X 0 := address_parent _ _ _ _
  have e : (w.step d).value = (w.step d).covariance 1 := by
    rw [PairStep.value,Continuation.exp_zero]
    rfl
  rw [a] at u
  rw [e,(w.step d).cross_eq]
  exact ⟨u.1.relax (w.shadow_bound d),u.2⟩

lemma single (h : OddState d) :
    |((w.old d).change).im| ≤ (w.step d).passedCost (r.bond z w.β) (r.oddBond z w.β) := by
  have t : (w.step d).TestField 0 d.ψ (r.bond z w.β) :=
    ⟨d.valid,r.bond_pos w.hz w.start,d.bond.here (r.threshold_floor.trans w.start)⟩
  rw [(w.old d).change_eq]
  exact (w.step d).shift_odd t (t.odd (r.oddBond_pos w.hz w.prev.pos)
    (h.two.here (r.threshold_floor.trans w.start)))

#print axioms pair
#print axioms single
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
