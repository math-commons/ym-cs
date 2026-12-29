import LevelPatchAction
/-!
# The local improvement pays the full number of possible peak positions uniformly in depth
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


variable {q d γ r : ℝ}

theorem all_peaks (h : 0 < w) (v : w ≤ 1) (y : 0 < γ) (a : 0 ≤ d)
    (b : π*δ ≤ 1) (z : π*δ ≤ SiteCut.Positive.allowance r)
    (e : d*(π*δ) + 4*γ ≤ q) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid A δ k l.val, ∀ s, faces s ≤ 648 → ∀ j,
      let N := site g.scheme s j
      let β := betaAt g.scheme j
      ∀ (I : Laws N) (S : Set (Field N)), MeasurableSet S →
        Descent S I m w β k q d →
        (∫ U, S.indicator (fun V => ‖I.a V‖) U ∂prior N) ≤ exp (-(2*γ*β)) * I.mass := by
  obtain ⟨t,rate⟩ := eventually_atTop.1 (thin (price h v m) y)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop t)]
    with k hk
  intro g s f j
  obtain ⟨j₀,_,j₁⟩ := priced g b z j
  have j₂ : (k:ℝ) ≤ π*δ * betaAt g.scheme j :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg k)
      (one_le_pow₀ (show (1:ℝ) ≤ l.val by exact_mod_cast g.dil.le))) (fraction g j)
  dsimp only
  intro I S x u
  refine ((u.gain ((Nat.cast_nonneg _).trans j₀) a j₂ e).bound x h v (exp_pos _)).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (rate _ (le_trans hk j₀)))
    (integral_nonneg fun _ => norm_nonneg _)
  have i := price h v m
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [face_count]
  exact mul_le_mul f (pow_le_pow_left₀ (by positivity) j₁ _) (by positivity) (by norm_num)

end Patch

#print axioms Patch.all_peaks

end YMCS.Level
