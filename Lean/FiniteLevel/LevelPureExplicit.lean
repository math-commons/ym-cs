import LevelPureThreshold
/-!
# Backward iteration of the explicit threshold
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

theorem explicit (hl : 32 ≤ l.val) (n : ℕ) (hq : 0 < q) (qr : q ≤ r) :
    Works l r q (radius l q n) n := by
  induction n generalizing q with
  | zero =>
    intro M β y J P a δ p w s b d k C A G h _
    cases h with
    | bare M hb route =>
      simp only [Budget,origin,Thermal.grid,observed,radius,pow_zero,div_one,one_mul,
        sub_self,norm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    obtain ⟨hu,uq⟩ := radius_le hl hq 1
    have ix : radius l q (n+1) = radius l (radius l q 1) n := by
      unfold radius
      rw [pow_succ' _ n,pow_one,div_div]
    rw [ix]
    intro N β y J P a δ p w' s b d k C A G h quiet
    cases h with
    | @step M γ C A n G F I b d old B route E W core fiber fit guard hb =>
      have e : (l.val:ℝ) * (γ/l.val) = γ := mul_div_cancel₀ γ (by exact_mod_cast l.ne_zero)
      rw [Quiet,e] at quiet
      exact (ih hu (uq.trans qr) old quiet.2).advance old.source.1 guard (radius_le hl hu _).2
        (uq.trans qr) (expansion hl hq) hb quiet.1

theorem radius_price (hl : 32 ≤ l.val) (hr : 0 < r) (h : 0 < β)
    (m : ((l.val:ℝ)^10)^n ≤ √β) :
    √β*r ≤ β*radius l r n := by
  have a := (radius_le hl hr n).1
  calc
    _ = √β * (((l.val:ℝ)^10)^n * radius l r n) := by
      have e : (l.val:ℝ) ≠ 0 := by exact_mod_cast l.ne_zero
      rw [radius,mul_div_cancel₀ _ (by positivity)]
    _ ≤ √β * (√β * radius l r n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m a.le) (sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc,Real.mul_self_sqrt h.le]

#print axioms explicit
#print axioms radius_price

end YMCS.Level.PureGuard
