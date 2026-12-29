import StillSpin
/-!
# A vacuum normalization price independent of level and coupling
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
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Still
open Drift
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
open Chosen
variable {m₂ : ℕ} {K₁ h₁ : ℝ}
variable {α₁ D : ℝ}
variable {h₂ : ℝ} {I₁ : Laws (site γ.scheme R 0)}

variable (b : Link P a h s δ p w r d i)

theorem one_link (pos : 0 < ξ) (low : ξ ≤ 1/2) (he : Source.Budget ε)
    (hd : 0 < δ) (ph : 0 < h) (ha : 0 < h₁) (inv : Slice.Admitted b.I.a)
    (eq : Slope.Check (ξ*ε) K k b.E b.I h₁ δ (√(b.β/l.val))⁻¹) :
    0 < priceAt b ∧ vacuum b.input ≠ 0 ∧ vacuum b.output ≠ 0 ∧
      ∃ z : ℂ, |z.re| ≤ Tariff.fee ξ l b.M δ 0 b.β k ∧ |z.im| ≤ π ∧
        vacuum b.output = (priceAt b:ℂ)*vacuum b.input*Complex.exp z := by
  let W := Classical.choose (b.core.kinetic.matched.2.2.1 (lift 0)
    (by rw [lift_zero]; exact small_one P.core.pos)).2
  have sm : Small (P.q/2) (lift (0 : Space b.M)) := by
    rw [lift_zero]
    exact small_one (half_pos P.core.pos)
  have in₀ : lift (0 : Space b.M) ∈ tube b.M h :=
    tube_small (by rw [inverse_coords,norm_zero]; exact ph.le) (by rw [inverse_coords])
  have j := trim_same (b.window _ sm W) in₀
  have pt := inv_pos.mpr (sqrt_pos.mpr b.pos)
  have gate : Small P.q (lift (0 : Space b.M)) := by
    rw [lift_zero]
    exact small_one P.core.pos
  have pre (g : SU) := b.core.kinetic.matched.2.2.2 _ (fun _ => g) gate
    (by rw [lift_zero,fixed_constant]; exact small_one P.core.pos)
  obtain ⟨F,u,log⟩ := eq 0 (by rw [norm_zero]; exact (half_pos ha).le) W
  have nul := vanish inv lift_zero (by rw [lift_zero,center_one]) pre (div_pos hd pt) u log
  have val := Tariff.transfer volume he pos low pt (div_pos hd pt) inv j nul log
  rw [CubeTest.heat_eq b.pos] at val
  have good : Tariff.allowance ξ l b.M 0 = Tariff.fee ξ l b.M δ 0 b.β k := by
    simp [Tariff.allowance,Tariff.fee]
  rw [good] at val
  obtain ⟨x₀,x₁,z,g,m,e⟩ := val
  have aa : b.I.a (b.E.center (lift 0)) = vacuum b.input := by rw [lift_zero,center_one]; rfl
  rw [aa] at x₀ e
  have ex : (trimTube b.W h).cut.applyK (b.β/l.val) b.I.a (lift 0) =
      vacuum b.output := by rw [lift_zero]; rfl
  rw [ex] at x₁ e
  exact ⟨common_pos W volume pt (div_pos hd pt),x₀,x₁,z,g,m,e⟩

#print axioms one_link


end Still

end YMCS.Level.PureGuard
