import LevelChosenLink
/-!
# Existence of a tracked history with exactly the original endpoints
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
namespace Chosen
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
theorem Tracked.append (f : Tracked P a h s δ p w r d n X)
    (b : Link P a h s δ p w r d n) (e : X n = b.input) :
    Tracked P a h s δ p w r d (n+1) (Function.update X (n+1) b.output) := by
  intro j hj
  by_cases h : j = n
  · subst j
    exact ⟨b,by simpa using e,Function.update_self _ _ _⟩
  obtain ⟨t,u,v⟩ := f j (by omega)
  exact ⟨t,(Function.update_of_ne (by omega : j ≠ n+1) _ _).trans u,
    (Function.update_of_ne (by omega : j+1 ≠ n+1) _ _).trans v⟩

theorem follow (c : Choice P a h s δ p w r d m) (k : ℕ)
    (route : P.Has n M β C A G) (hb : 0 < β) (hm : Tall m M) :
    ∃ I X, Recorded P a h s δ p w r d n M β k I X ∧ Tracked P a h s δ p w r d n X := by
  unfold Plan.Has at route
  induction route with
  | @first M β b G v =>
    refine ⟨_,fun _ => ⟨M,β,Laws.start M β k⟩,⟨?_,rfl,?_⟩,?_⟩
    · simp only [startRecord,origin,pow_zero,one_mul,Thermal.grid]
    · intro i hi; omega
    · intro i hi; omega
  | @next N β C A n G F prev B step ok price ih =>
    have hp : 0 < (l.val : ℝ) := by positivity
    have pb : 0 < β := (div_pos_iff_of_pos_right hp).mp hb
    have tall : Tall m (fine l N) := fun i =>
      (hm i).trans (Nat.le_mul_of_pos_left _ l.prop)
    obtain ⟨I,X,⟨x₀,x₁,_⟩,hist⟩ := ih pb tall
    have post : P.Has (n+1) N (β/l.val) (Schur.step l N 1 C) B.output F :=
      .next prev B step ok price
    obtain ⟨E,W,v,w₁,_,j,z⟩ := c.room.step (B:=B) prev post (√(β/l.val))⁻¹
      (inv_pos.mpr (sqrt_pos.mpr hb))
    let t : Link P a h s δ p w r d n :=
      ⟨N,β,I,C,A,G,F,B,E,W,prev,v,w₁,j,c.guard hm j z,z,hb⟩
    have u := hist.append t x₁
    refine ⟨_,_,⟨?_,Function.update_self _ _ _,u.reel⟩,u⟩
    rw [Function.update_of_ne (by omega : 0 ≠ n+1),x₀,start_step]

#print axioms follow

end Chosen

end YMCS.Level.PureGuard
