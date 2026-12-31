import JetRefineStep
/-!
# Common denominators on initial segments of the history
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
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

lemma one_at {m : ℕ} (hm : m ≤ h.n+1) : 1 ≤ (t.frame m).scale := by
  rcases m with _ | i
  · rw [← show (t.edge 0).first = t.frame 0 from t.before 0]
    exact r.threshold_one.trans (t.edge 0).w.start
  rw [← show (t.edge ⟨i,hm⟩).last = t.frame (i+1) from t.after ⟨i,hm⟩]
  exact r.threshold_one.trans (t.edge ⟨i,hm⟩).w.floor

lemma lower {m j : ℕ} (hm : m ≤ h.n+1) (hj : j ≤ m) :
    (t.frame m).scale ≤ (t.frame j).scale := by
  rw [t.scale _ hm,t.scale _ (hj.trans hm)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast l.property) (by omega)) (output_pos _).le

lemma lower_power {m j : ℕ} (hm : m ≤ h.n+1) (hj : j ≤ m) (n : ℕ) {x : ℝ} (b : 0 ≤ x) :
    x / (t.frame j).scale^n ≤ x / (t.frame m).scale^n :=
  div_le_div_of_nonneg_left b (pow_pos (one_pos.trans_le (t.one_at hm)) n)
    (pow_le_pow_left₀ (zero_le_one.trans (t.one_at hm)) (t.lower hm hj) n)

lemma prefix_mass {m : ℕ} (hm : m ≤ h.n+1) (n : ℕ) :
    ∑ i ∈ prefixSet (h.n+1) m, r.major n (h.x i) / (t.frame (i.val+1)).scale^n ≤
      r.mass n / (t.frame m).scale^n := by
  have b (i) := (r.major_pos (t.xpos i) n).le
  refine (sum_le_sum (fun i q => t.lower_power hm ((in_prefix i).mp q) n (b i))).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => b i)).trans
      (r.major_sum h.physical.steps n)) (pow_nonneg (zero_le_one.trans (t.one_at hm)) n)

#print axioms lower
#print axioms prefix_mass
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
