import JetShadeFields
/-!
# Propagation of the imaginary components through gauge-invariant extension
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
lemma in_patch {U : Field M} (h : InPatch p U) : Reenters p.t p.c U := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨U,⟨a,by simpa using b,c⟩,1,?_⟩
  funext i
  simp [Torus.rotate]

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
theorem imaginary_mean (h : OddState d) (i : Fin 2) :
    Runs p r.a w.D.output w.F X i (oddPart (w.means d i)) (r.oddLeaf z w.F) :=
  ((w.step d).run_odd r.four w.edge d.regular (w.step d).wp
    (w.step d).chart i rfl (h.one i)).weaken (w.leaf_sum d)

theorem imaginary_connected (h : OddState d) :
    Runs p r.a w.D.output w.F X 0 (oddPart (w.connected d)) (r.oddBond z w.F) := by
  have fix : GaugeFixed (oddPart (w.step d).covariance) := fun t V =>
    congrArg (fun u : ℂ => Complex.I*(u.im:ℂ)) ((w.step d).covariance_regular.2 t V)
  have v := (w.step d).run_odd r.four w.edge (w.old d).valid (w.old d).wp
    (w.old d).chart 0 rfl h.two
  change Runs (w.step d).p r.a (w.step d).B.output (w.step d).output X 0
    (oddPart (w.old d).combined) (r.oddBond z w.F)
  rw [(w.old d).odd_combined]
  exact (v.sum (Carry.inject r.four w.shadow_pos.le (fix.orbits p) (w.pair d h).1)).weaken
    (w.bond_sum d)

theorem grow_odd (u : w.Follows d e) (h : OddState d) : OddState e := by
  constructor
  · intro i
    refine (w.imaginary_mean d h i).agree 0 ?_
    intro U v
    rw [sub_zero]
    simp only [oddPart,u.raw i U (in_patch v)]
  refine (w.imaginary_connected d h).agree (oddPart (w.connected d) 1) ?_
  intro U v
  simp only [oddPart,u.centered U (in_patch v),Complex.sub_im,Complex.ofReal_sub,mul_sub]

#print axioms imaginary_mean
#print axioms imaginary_connected
#print axioms grow_odd
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
