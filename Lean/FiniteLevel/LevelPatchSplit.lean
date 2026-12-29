import LevelPatchThermal
/-!
# Splitting a uniform exponential step budget between the two real errors
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


variable {q d γ r ρ : ℝ}

theorem halves {t x : ℝ} (f : log 2 ≤ γ*β) (b : 0 ≤ t)
    (a : β = (l.val:ℝ)*t) (y : 8*l.val*γ ≤ ρ) (h : x ≤ exp (-(t*ρ/4))) :
    exp (-(2*γ*β)) + x ≤ exp (-(γ*β)) := by
  have u : x ≤ exp (-(2*γ*β)) := by
    apply h.trans
    rw [Real.exp_le_exp,a]
    linarith only [mul_le_mul_of_nonneg_left y b]
  apply le_trans (add_le_add le_rfl u)
  rw [← two_mul,← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,Real.exp_le_exp]
  rw [exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [f]

theorem charge (y : 0 < γ) (a : 0 < ρ) (v : 8*l.val*γ ≤ ρ)
    (b : π*δ ≤ 1) (z : π*δ ≤ SiteCut.Positive.allowance r) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid A δ k l.val, ∀ s, faces s ≤ 648 → ∀ j,
      let M := site g.scheme s j
      let t := betaAt g.scheme j
      let β := betaAt g.scheme (j+1)
      exp (-(2*γ*β)) + (Noise.law M t).real (Noise.failure M ρ) ≤ exp (-(γ*β)) := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop y
  filter_upwards [t.eventually (eventually_ge_atTop (log 2)),
    Noise.thermal (A:=A) (m:=l.val) a b z] with k c h
  intro g s f j
  have d : log 2 ≤ γ*betaAt g.scheme (j+1) :=
    le_trans c (mul_le_mul_of_nonneg_left (priced g b z _).1 y.le)
  exact halves d ((Nat.cast_nonneg _).trans (priced g b z j).1)
    (fine_beta (B:=g.scheme) (l:=l) rfl j).symm v (h g s f j)

end Patch

#print axioms Patch.halves
#print axioms Patch.charge

end YMCS.Level
