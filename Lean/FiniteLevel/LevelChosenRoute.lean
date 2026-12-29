import LevelChosenStep
/-!
# Assembling the signed route with a single local witness per interface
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
def Selected (P : Plan l 1) (a h s δ p w r σ : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → ∃ b : Link P a h s δ p w r d i, b.aligned X ∧
    Phase (trimTube b.W h) s (b.β/l.val) b.I b.pos.le (clockAt l d σ X (i+1)/2)

variable {g : Grid D₀ θ k l.val}

theorem interior (c : Buffered P a h s δ p w r u₀ d m)
    (fund : InnerRates g s r σ u₀ d m b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) k J X)
    (rep : InnerRemoval u₀ r b₀ k z q v n X) (ph : Selected P a h s δ p w r σ d n X) :
    ActualRoute l s h σ d n X ∧ ∀ i, i < n → Push l k s σ i (X i) (X (i+1)) := by
  have last : AtMesh g.scheme R j (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have time := f.2.2.timing g.dil fund.pos fund.fast last
  have u := (f.support c.choice fund.ready sz).1
  have mesh := fun i (v : i ≤ n) => f.2.2.mesh (S:=g.scheme) rfl last v
  have step (i : ℕ) (hi : i < n) : Push l k s σ i (X i) (X (i+1)) ∧
      Analyzed (account s σ d X) i (clockAt l d σ X (i+1)/2) := by
    have b := mesh (i+1) hi
    have t : Tall m (X (i+1)).shape := by rw [b.1]; exact tall_site fund.height _ _
    have cost := fund.noise R sz _ _ _ ((f.2.2 i hi).previous rfl b) b
    obtain ⟨b₁,meet,g₁⟩ := ph i hi
    refine b₁.interior c meet t ?_ cost g₁
    by_cases e : i = 0
    · rw [e,f.1]
      exact initial_peak fund c.choice.inner sz j n
    exact fund.inner R sz _ _ (mesh i hi.le) (rep i (Nat.pos_of_ne_zero e) hi)
  refine ⟨⟨c.choice.profile f.2.2 u.1,c.choice.delay,fun _ _ => rfl,
    fun i _ => (profile_one h d i X).symm,fun i _ => integral_nonneg fun _ => norm_nonneg _,
    ?_,fun i hi => (step i hi).2,one_le_pow₀ (by exact_mod_cast l.prop),
    time.large,time.cool,time.back,u.initial d l⟩,fun i hi => (step i hi).1⟩
  intro i _
  refine ⟨(exp_pos _).le,?_⟩
  change exp (-(8*σ*(X i).coupling)) ≤ _
  rw [mul_assoc (-8:ℝ),reset]
  exact le_of_eq (congrArg Real.exp (by ring))

#print axioms interior

end Chosen

end YMCS.Level.PureGuard
