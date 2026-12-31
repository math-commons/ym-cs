import JetCarryGrow
/-!
# Absolute drift at the identity and a common global bound for shifted marks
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
variable (e : State r X z w.D.output w.F)

lemma fee_bound (i : Fin 2) : (w.step d).fee ((w.step d).w i) ≤ r.leaf z w.F := by
  have h := r.leaf_step w.hz w.floor
  have m := r.leaf_pos w.hz w.start
  have n := (w.step d).fee_pos ((w.step d).wp i)
  refine (le_mul_of_one_le_left n.le r.big).trans ?_
  exact le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ r.leaf z w.β / (l.val:ℝ)^4)) h

lemma increment_bound : ‖w.increment d‖ ≤ r.bond z w.F := by
  have t := (w.old d).combined_bound d.zero
  have b := (w.step d).fee_pos ((w.old d).wp 0)
  have q := r.bond_pos w.hz w.start
  refine t.trans ((le_mul_of_one_le_left (add_nonneg b.le (w.step d).birth_pos.le) r.big).trans ?_)
  rw [mul_add]
  refine le_trans ?_ (r.bond_step w.hz w.floor)
  exact add_le_add (le_add_of_nonneg_left (by positivity : 0 ≤ r.bond z w.β / (l.val:ℝ)^4))
    (mul_le_mul_of_nonneg_left (w.new_price d) r.pos.le)

lemma drift_bound (u : w.Follows d e) (i : Fin 2) :
    ‖e.φ i 1 - d.φ i 1‖ ≤ r.cap * units z w.F := by
  rw [u.raw _ _ (returns_one p)]
  have t := (w.step d).drift d.regular (w.step d).wp (w.step d).chart i
  have v : 0 < r.leaf z w.F := r.leaf_pos w.hz w.floor
  exact t.trans ((w.fee_bound d i).trans ((by linarith : r.leaf z w.F ≤ 2*r.leaf z w.F).trans
    (Rule.cap_leaf w.hz w.floor)))

lemma scaled : 2*units z w.F ≤ units z w.β := by
  rw [units_scale l z w.β]
  have h : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  exact mul_le_mul_of_nonneg_right
    (h.trans (le_self_pow₀ (by linarith) (by decide))) (units_pos w.hz w.fp).le

lemma centered_price (u : w.Follows d e) (i : Fin 2) :
    PricedField (r.cap * units z w.β) (fun V => e.φ i V - d.φ i 1) := by
  refine ⟨(e.regular i).1.meas.sub measurable_const,fun V => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e.φ i 1) _).trans
    ((add_le_add ((e.span i).2 V) (w.drift_bound d e u i)).trans ?_)
  rw [← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left w.scaled r.cap_pos.le

#print axioms increment_bound
#print axioms centered_price
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
