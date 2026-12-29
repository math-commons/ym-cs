import LevelShellsTest
/-!
# A common summable profile suffices for the finite-level implication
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
namespace Shells
open Extract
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
open Vacuum.Angular
open YMCS.LatticePaths
variable {m₀ c₀ : ℕ → ℝ}
variable {f : ℕ → ℝ}
theorem criterion :
    ∃ L₀ tMax ρMax JMin : ℝ, 0 < tMax ∧ 0 < ρMax ∧ 0 ≤ JMin ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∃ P : Plan l 1,
      ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ ≤ ρMax →
        ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∀ t J : ℝ, ∀ ht : 0 < t, t ≤ tMax → JMin ≤ J →
          ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
                ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ →
                ∀ D, 0 < D → 8*θ ≤ D*t → ∀ E, 0 < E →
                ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → Summable f →
                  ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
                    Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
                    Joined g s h σ d ∧ ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
                    ∃ trial : Trial l k, Shared trial V ∧
                      ((∃ᶠ n in atTop, Shells.Check g P a h s δ p w r d ht J ρ E n f) →
                       Constructed k ∧ (trial.sees → GapAt k (2*k))) := by
  obtain ⟨L₀,t₀,ρ₀,J₀,pt,pρ,pJ,core⟩ := Extract.criterion
  refine ⟨L₀,t₀,ρ₀,J₀,pt,pρ,pJ,?_⟩
  intro l odd big high₀
  obtain ⟨P,plan⟩ := core l odd big high₀
  refine ⟨P,?_⟩
  intro a ρ ha hy hρ
  obtain ⟨h₀,ph,choose⟩ := plan a ρ ha hy hρ
  refine ⟨h₀,ph,?_⟩
  intro h hh small t J ht rate price₀
  obtain ⟨u,pu,run⟩ := choose h hh small t J ht rate price₀
  refine ⟨u,pu,?_⟩
  intro v hv le
  obtain ⟨e,pe,f⟩ := run v hv le
  refine ⟨e,pe,?_⟩
  intro s hs sg
  obtain ⟨d,upper,z,w₀⟩ := f s hs sg
  refine ⟨d,upper,z,?_⟩
  intro δ hd s₁
  obtain ⟨p,w,r,m,b,σ₀,θ₀,ps,pθ,levels⟩ := w₀ δ hd s₁
  refine ⟨p,w,r,m,b,σ₀,θ₀,ps,pθ,?_⟩
  intro σ hσ cost θ hθ tiny D hD top E hE F pos summ
  apply ((levels σ hσ cost θ hθ tiny D hD top E hE).and_eventually
    (Shells.eventual (l:=l) hD hθ hE pos summ)).mono
  rintro k ⟨⟨g,y,o,j,V,v₀,obs,trial,share,gap⟩,bill⟩
  exact ⟨g,y,o,j,V,v₀,obs,trial,share,fun test =>
    gap (test.mono fun n z => check z (bill g n))⟩

#print axioms criterion

end Shells

end YMCS.Level.PureGuard
