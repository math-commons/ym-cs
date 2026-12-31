import JetStationarySource
/-!
# Stationary transport plus a new covariance at each step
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
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (x : Reference d.frame) (y : RealBond d.frame)

def added (V : Field w.M) := y.ψ (w.lift V) + (w.rawPair d x).principal V

lemma added_real (V : Field w.M) : (w.added d x y V).im = 0 := by
  rw [added,Complex.add_im,y.real,zero_add]
  rfl

lemma added_orbits : OnOrbits p (w.added d x y) := by
  have u := center_orbits (w.step d).move w.edge.center y.valid.2
  intro U V a b h
  exact congrArg₂ (· + ·) (u U V a b h) ((w.rawPair d x).regular.orbits p U V a b h)

theorem added_size :
    Runs p r.a w.D.output w.F X 0 (w.added d x y) (r.bond z w.F) := by
  have q := ((y.size).advance w.edge).sum (w.principal_price d x)
  have pos := mul_pos r.pos ((w.step d).fee_pos ((w.old d).wp 0))
  exact q.weaken ((add_le_add (le_add_of_nonneg_right pos.le)
    (mul_le_mul_of_nonneg_left (w.new_price d) r.pos.le)).trans (r.bond_step w.hz w.floor))

lemma inherited_fee :
    Runs p r.a w.D.output w.F X 0 (fun U => (w.step d).conditional d.ψ U - d.ψ (w.lift U))
      (r.B*(w.step d).fee ((w.old d).w 0)) := by
  have v := ((w.step d).conditional_regular d.valid.1 d.valid.2).2
  have o := diff_orbits (w.step d).move w.edge.center d.valid.2 v
  refine Carry.inject r.four ((w.step d).fee_pos ((w.old d).wp 0)).le o ?_
  obtain ⟨Q,q,h⟩ := (w.step d).fee_paid (w.old d).valid (w.old d).wp (w.old d).chart 0
  have site : (w.old d).q 0 = address _ X 0 := rfl
  simp only [Function.comp_apply,site,address_parent] at q
  refine ⟨0,Q,q,fun u b k => ?_⟩
  simp only [sub_zero,w.edge.center.read d.valid.2 b]
  exact h u b k

theorem added_error :
    Runs p r.a w.D.output w.F X 0 (fun U => w.connected d U - w.added d x y U)
      (r.oddBond z w.F) := by
  have q := (((y.error.advance w.edge).sum (w.inherited_fee d)).sum (w.discarded_price d x))
  refine (q.weaken (w.bond_sum d)).agree 0 ?_
  intro U _
  change (w.step d).conditional d.ψ U + (w.step d).covariance U -
      (y.ψ (w.lift U) + (w.rawPair d x).principal U) =
    (d.ψ (w.lift U) - y.ψ (w.lift U) +
      ((w.step d).conditional d.ψ U - d.ψ (w.lift U))) +
      ((w.step d).covariance U - (w.rawPair d x).principal U) - 0
  ring

#print axioms added_size
#print axioms added_error
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
