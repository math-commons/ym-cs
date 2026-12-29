import LevelInnerGrid
/-!
# Both observed and scalar comparisons use only the interior peak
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}

theorem Passage.interior (c : Buffered P a h s δ p w r u₀ d m)
    (f : Passage P a h s δ p w r d i x y)
    (xx : X i = x) (yy : X (i+1) = y) (tall : Tall m y.shape)
    (peak : PeakAt u₀ r σ x) (cost : Surcharge r σ x y)
    (phase : PhaseTest P a h s δ p w r d i x y t) :
    Push l k s σ i x y ∧ Analyzed (account s σ d X) i t := by
  have bill := peak.charge cost
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    have ph := phase B (F:=F) core fiber fit guard back pos rfl rfl
    have small := c.inner tall back guard
    constructor
    · let Q := fun J : Laws (fine l M) => J.out (Cut.whole l M) pos.le
      refine ⟨Q,?_,?_,(one_step small I pos.le).trans bill⟩
      · intro J K
        simpa only [one_smul] using (apply_ratio (l:=l) (M:=M) pos.le 1 1 J K)
      have e : (l.val:ℝ) * (β/l.val) = β :=
        mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
      change Q (observed l 1 k i β _) = observed l 1 k (i+1) (β/l.val) M
      simp only [Q,observed,e,div_one,max_eq_left pos.le]
    obtain ⟨g₀,j₀,lo,mid,hi,accept⟩ := small
    have gd : Noise.Local g₀ r (β/l.val) (exp (-(2*(8*σ)*β))) I (account s σ d X) i := by
      refine ⟨j₀,pos.le,?_,?_,?_⟩
      · simp only [Contour.Guard.peak,hi,lo]
        exact peak
      · change _ ≤ exp (-(8*σ*(X i).coupling))
        rw [xx]
        exact cost
      · change _ = fullMass (X i)
        rw [xx]
        rfl
    refine phase_step gd accept mid ?_ ?_ ?_ ?_ ph
    · change _ = capTrace s (X i)
      rw [xx]
      rfl
    · change _ = capTrace s (X (i+1))
      rw [yy]
      rfl
    · change _ = capMass s (X i)
      rw [xx]
      rfl
    · change _ = capMass s (X (i+1))
      rw [yy]
      rfl

#print axioms Passage.interior

end YMCS.Level.PureGuard
