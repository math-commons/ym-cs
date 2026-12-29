import LevelReturnShape
/-!
# The thermal variation, five-box and clover tests with one common finite level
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

open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible

theorem trial_boxes (p₀ : 0 < K₀) (hl : 2 ≤ l.val) (b : g.scheme.Boxes K₀ (2*K₀))
    (t : Trial l K₀) (sees : t.sees) : GapAt K₀ (2*K₀) := by
  obtain ⟨K,f,test⟩ := sees
  have pos := t.free.pos
  have z : 0 < t.free.size/4 := by positivity
  have w := PureLadders.stops (S:=t.scheme) t.ladders z t.small
  have y := (volume_rate z t.small).2.2.trans t.decay
  have many := CloverReadings.tests test w z y hl zero_lt_one (mul_pos t.pos z) f
  have e : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
  have a : Tendsto (Signal.distance t.free l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt e)
  have j : ∀ᶠ i in atTop, 0 < Signal.distance t.free l i :=
    Eventually.of_forall (fun _ => by unfold Signal.distance; positivity)
  exact (AxialTests.signal (c:=t.free) (integral_iff.mp
    (many.integral (Signal.distance t.free l))) a j).gap (b.scalar (by omega))

def Joined (g : Grid D θ K₀ l.val) (s h σ : ℝ) (d : ℕ) : Prop :=
  ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (K₀:ℤ) V ∧
    ∃ t : Trial l K₀, Shared t V ∧
      (∀ R, StableCaps g R s h σ d → Observations g.scheme l K₀ R) ∧
      ((∃ᶠ n in atTop, ShapeTest g s h σ d n) → Constructed K₀ ∧
        (t.sees → GapAt K₀ (2*K₀)))

theorem joined (hl : 32 ≤ l.val) (hk : 16 ≤ K₀) (w₀ : slack K₀ ≤ tolerance (2*K₀))
    (u : Ready g (s/2) σ) (v : Matched g) : Joined g s h σ d := by
  obtain ⟨V,v₀,obs,t,share,_⟩ := v
  refine ⟨V,v₀,obs,t,share,fun _ c => c.observations hl u.2.2.2.1,?_⟩
  intro y
  have b := shape_boxes hk w₀ u y
  exact ⟨b.plane (by omega),trial_boxes (g:=g) (by omega) (by omega) b t⟩

#print axioms trial_boxes
#print axioms joined

end YMCS.Level.PureGuard
