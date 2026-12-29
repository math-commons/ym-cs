import PhysicalLog

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned
open YMCS.RootSplit
variable [LinearOrder (Free l M)]


variable {g : Frames M} {t δ : ℝ}

omit [LinearOrder (Free l M)] in
theorem expect_rotation (W' : Form (bare l M τ energy (rotate g V) (rotate (expand l M g) U)))
    (p : 0 < t) (e : 0 < δ) (β : ℝ) (k : ℤ) (A : Finset (Free l M)) :
    expectation μ W' β k t δ A = expectation μ W β k t δ A := by
  let R : Modes l M ≃ᵐ Modes l M := MeasurableEquiv.piCongrRight
    (fun i => (high l M g i).toHomeomorph.toMeasurableEquiv)
  have b := YMCS.Conditioned.rotations μ (div_pos e p) (high l M g)
  let ν := product (ι := Free l M) μ (δ/t)
  have h : ν.map R = ν := b.map_eq
  have y := integral_map_equiv (μ := ν) R
    (fun X => varying W' (density β k) t (onMask A X))
  rw [h] at y
  refine y.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  have c : onMask A (R X) = fun i => high l M g i (onMask A X i) := by
    funext i
    simp only [onMask]
    split
    · rfl
    · exact (map_zero _).symm
  have f : Previous energy U g := Eventually.of_forall fun _ => energy_rotated _ _
  change varying W' (density β k) t (onMask A (R X)) = _
  rw [c]
  exact varying_pair W W' f _ _ _ ((signed β k).inv _ _) ((signed β k).inv _ _)

theorem LocalLog.unique_part {ι : Type} [LinearOrder ι] [Fintype ι] {I J : Finset ι → ℂ}
    {f g : ι → Finset ι → ℂ} {r : ℝ} (a : LocalLog I r f) (b : LocalLog J r g)
    (h : ∀ A, I A = J A) (x : ι) : part f x = part g x :=
  YMCS.RootSplit.invariant a.masks b.masks x (fun A => by rw [h,h])

theorem part_rotation {V' : Field M} {U' : Field (fine l M)}
    (W' : Form (bare l M τ energy V' U')) (v : V' = rotate g V) (u : U' = rotate (expand l M g) U)
    (p : 0 < t) (e : 0 < δ) {c c' : Free l M → Finset (Free l M) → ℂ} {r : ℝ}
    (b : LocalLog (expectation μ W β k t δ) r c)
    (d : LocalLog (expectation μ W' β k t δ) r c') (x : Free l M) :
    part c' x = part c x := by
  subst V' U'
  exact d.unique_part b (expect_rotation μ W W' p e β k) x


end
end YMCS.Torus.Vacuum.Slice
