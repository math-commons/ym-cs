import SerialLater
/-!
# The one-sided shell criterion after any preassigned number of early charts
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
theorem after_segment :
    ∃ L₀ : ℝ,
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∃ P : Plan l 1, ∀ j : ℕ,
      ∃ tMax ρMax JMin : ℝ, 0 < tMax ∧ 0 < ρMax ∧ 0 ≤ JMin ∧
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
                ∀ Λ : ℝ, 0 ≤ Λ →
                  ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
                    Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
                    Joined g s h σ d ∧ ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
                    ∃ trial : Trial l k, Shared trial V ∧
                      ((∃ᶠ n in atTop, Shells.LaterFourth j g P a h s δ p w r d ht J ρ E n Λ) →
                       Constructed k ∧ (trial.sees → GapAt k (2*k))) := by
  obtain ⟨L₀,t₀,ρ₀,J₀,pt,pρ,pJ,core⟩ := Shells.fourth
  refine ⟨L₀,?_⟩
  intro l odd big high₀
  obtain ⟨P,plan⟩ := core l odd big high₀
  refine ⟨P,fun j => ?_⟩
  obtain ⟨U,pay⟩ := Serial.initial_segment (by omega : 2 ≤ l.val) P j
  refine ⟨min t₀ U.rate,min ρ₀ U.radius,max J₀ U.cost,lt_min pt U.pt,
    lt_min pρ U.pr,le_max_of_le_left pJ,?_⟩
  intro a ρ ha hy hρ
  obtain ⟨h₀,ph,choose⟩ := plan a ρ ha hy (le_min_iff.mp hρ).1
  refine ⟨min h₀ ρ,lt_min ph hy,?_⟩
  intro h hh small t J ht rate price₀
  obtain ⟨u,pu,run⟩ := choose h hh (le_min_iff.mp small).1 t J ht
    (le_min_iff.mp rate).1 (max_le_iff.mp price₀).1
  refine ⟨u,pu,?_⟩
  intro v hv le
  obtain ⟨e,pe,f⟩ := run v hv le
  refine ⟨e,pe,?_⟩
  intro s hs sg
  obtain ⟨d,upper,z,w₀⟩ := f s hs sg
  refine ⟨d,min upper U.cap,lt_min z U.pos,?_⟩
  intro δ hd s₁
  obtain ⟨p,w,r,m,b,σ₀,θ₀,ps,pθ,levels⟩ := w₀ δ hd (le_min_iff.mp s₁).1
  refine ⟨p,w,r,m,b,σ₀,θ₀,ps,pθ,?_⟩
  intro σ hσ cost θ hθ tiny D hD top E hE Λ pos
  have v₁ : Serial.Within U t J ρ δ := ⟨(le_min_iff.mp rate).2,(le_min_iff.mp hρ).2,
    (max_le_iff.mp price₀).2,(le_min_iff.mp s₁).2⟩
  apply ((levels σ hσ cost θ hθ tiny D hD top E hE Λ pos).and_eventually
    (eventually_ge_atTop (1:ℕ))).mono
  rintro k ⟨⟨g,y,o,tr,V,v₀,obs,trial,share,gap⟩,hk⟩
  have v₂ := add_early (a:=a) (s:=s) (p:=p) (w:=w) (r:=r) (ht:=ht) (E:=E) (Λ:=Λ)
    pay v₁ hh b.choice.delay hd (le_min_iff.mp small).2 hk g
  exact ⟨g,y,o,tr,V,v₀,obs,trial,share,fun test =>
    gap ((test.and_eventually v₂).mono fun _ e => e.2 e.1)⟩

#print axioms after_segment

end Shells

end YMCS.Level.PureGuard
