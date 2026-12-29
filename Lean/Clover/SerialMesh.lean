import SerialInduct
/-!
# Uniform starting depth for all boxes above a terminal coupling floor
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

variable {j : ℕ} {β₀ : ℝ}

lemma at_coupling (e : Recorded P a h s δ p w r d n M β k I X) (hi : i ≤ n) :
    (X i).coupling = (l.val:ℝ)^(n-i)*β := by
  induction hi using Nat.decreasingInduction with
  | self => rw [e.2.1,Nat.sub_self,pow_zero,one_mul]
  | of_succ i t ih =>
    have back {L R : Record} (f : Passage P a h s δ p w r d i L R) :
        L.coupling = l.val * R.coupling := by
      cases f with
      | @push N b => exact (mul_div_cancel₀ b (by positivity : (l.val:ℝ) ≠ 0)).symm
    rw [back (e.2.2 i t),ih,show n-i = n-(i+1)+1 by omega,pow_succ',mul_assoc]

lemma begins (e : Recorded P a h s δ p w r d n M β k I X) (hb : 0 < β) :
    Starts k (X 0) := by
  rw [e.1]
  exact ⟨show 0 < (l.val:ℝ)^n*β from by positivity,rfl⟩

theorem early (hl : 2 ≤ l.val) (j : ℕ) (hb : 0 < β₀) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, j ≤ n ∧ ∀ {P : Plan l 1} {a h s p w r : ℝ} {d : ℕ}
      {M : Shape} {β : ℝ} {k : ℕ} {I : Laws M} {X : ℕ → Record},
      β₀ ≤ β → Recorded P a h s δ p w r d n M β k I X → Fine X j ε δ := by
  have z : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
  have g₀ : Tendsto (fun n : ℕ => (l.val:ℝ)^n*β₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt z).atTop_mul_const hb
  obtain ⟨N,slow⟩ := eventually_atTop.1
    ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp g₀)).eventually
      (gt_mem_nhds (lt_min he hd)))
  filter_upwards [eventually_ge_atTop (N+j)] with n hn
  refine ⟨by omega,?_⟩
  intro P a h s p w r d M β k I X high rec₀ i hi
  unfold fluct
  rw [at_coupling rec₀ (by omega : i+1 ≤ n)]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity : 0 < √((l.val:ℝ)^(n-(i+1))*β₀))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ (l.val:ℝ)^(n-(i+1)))))
    |>.trans (by simpa only [Function.comp_apply,one_div] using
      (slow (n-(i+1)) (by omega)).le))

#print axioms at_coupling
#print axioms early

end Serial

end YMCS.Level.PureGuard
