import LevelPairedMajor
/-!
# The majorant has exactly the original total variation at every depth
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

theorem major_mass (l : ℕ+) (n : ℕ) (M : Shape) (k : ℕ) (β : ℝ) :
    (observed l 1 k n β M).zP = (origin l n M β (↑(2*k:ℕ))).mass := by
  induction n generalizing M β with
  | zero =>
    unfold origin
    rw [pow_zero,one_mul,observed]
    exact integral_congr_ae (ae_of_all _ fun U => (even_norm k β U).symm)
  | succ n ih =>
    have e (I : Laws (fine l M)) (s : ℝ) (h : 0 ≤ s) :
        (I.out (Cut.whole l M) h).zP = I.zP := Cut.exact h I.ip
    rw [observed,e,ih,origin,origin,shift_grid,pow_succ,mul_assoc]

theorem full_major (l : ℕ+) (n : ℕ) (M : Shape) (k : ℕ) (β : ℝ) :
    Major (observed l 1 (↑(2*k:ℕ)) n β M) (observed l 1 k n β M) := by
  induction n generalizing M β with
  | zero => exact start_major _ _ _
  | succ n ih =>
    rw [observed,observed]
    exact (ih _ _).step _ _

theorem Major.tail {J : Laws M} (h : Major I J) (r : ℝ) :
    outside r I ≤ ∫ U, J.p U * (exterior M r).w U ∂prior M := by
  rw [outside_eq]
  refine integral_mono (I.ia.norm.indicator (MeasurableSet.univ.diff (borel _ _)))
    ((exterior M r).weight J.ip) fun U => ?_
  by_cases x : flat r U
  · rw [Set.indicator_of_notMem (show U ∉ Set.univ \ Noise.region M r from fun y => y.2 x)]
    exact mul_nonneg ((norm_nonneg _).trans (h U)) (Test.lo _ _)
  rw [Set.indicator_of_mem (show U ∈ Set.univ \ Noise.region M r from ⟨Set.mem_univ _,x⟩),
    exterior_one U x,mul_one]
  exact h U

#print axioms major_mass
#print axioms full_major
#print axioms Major.tail

end YMCS.Level.PureGuard
