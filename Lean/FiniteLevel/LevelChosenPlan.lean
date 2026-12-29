import LevelChosenLevels
/-!
# A plan with common terminal and phase budgets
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
open Joint
theorem joint_plan :
    ∃ L₀ D₁ : ℝ, 0 < D₁ ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∃ P : Plan l 1,
      ∀ a ρ : ℝ, 0 < a → 0 < ρ →
        ∃ h₀ κ, 0 < h₀ ∧ 0 < κ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                ∀ t J τ A : ℝ, 0 < t → 0 ≤ J → 0 < τ → 0 ≤ A →
                ∃ p₀ : PhaseConstants, p₀.κ = κ ∧ p₀.K = 8*τ^2 ∧ p₀.A = A+D₁ ∧
                49 ≤ p₀.C ∧ p₀.κ+2*p₀.c^2 ≤ 1/2 ∧
                ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
                ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ →
                ∀ D, 0 < D → 8*θ ≤ D*t → ∀ E, 0 < E →
                  ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
                    Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
                    Joined g s h σ d ∧ ∃ L z η ξ, Joint.Setup g P a h s δ p w r u₀ d m L z t J ρ η ξ σ p₀ D₁ τ E := by
  obtain ⟨D₁,pD,ratio⟩ := noise_cost
  obtain ⟨L₁,go⟩ := trace_tests
  obtain ⟨L₂,y⟩ := gentle (τ:=1) zero_lt_one
  refine ⟨max L₁ L₂,D₁,pD,?_⟩
  intro l odd big high
  obtain ⟨e₁,e₂⟩ := max_lt_iff.mp high
  obtain ⟨P,main⟩ := go l odd big e₁
  obtain ⟨b,hb,frames⟩ := frame_estimate
  obtain ⟨K,c,hk,hc,law⟩ := (Higher.root_all P).wide.estimates b (by omega)
    (y l odd (by omega) e₂)
  obtain ⟨L,_,use⟩ := main b K c hb hk hc frames law
  refine ⟨P,?_⟩
  intro a ρ ha hy
  obtain ⟨h₀,η,κ,ξ,hp,_,hp₀,choice⟩ := use a ρ ha hy
  refine ⟨h₀,min κ (1/4),hp,lt_min hp₀ (by norm_num),?_⟩
  intro h hh sm
  obtain ⟨rates,limit,pos,cuts⟩ := choice h hh sm
  refine ⟨limit,pos,?_⟩
  intro u₀ hu low
  obtain ⟨e,pe,select₀⟩ := cuts u₀ hu low
  refine ⟨min e (Joint.outer u₀),lt_min pe (by unfold Joint.outer; positivity),?_⟩
  intro s hs cost
  obtain ⟨small,nest⟩ := le_min_iff.mp cost
  obtain ⟨d,upper,pd,scheme⟩ := select₀ s hs small
  refine ⟨d,upper,pd,?_⟩
  intro δ hδ fine₀
  obtain ⟨p,w,r,m,buffer,moves,room⟩ := scheme δ hδ fine₀
  refine ⟨p,w,r,m,buffer,?_⟩
  intro t J τ A ht nn pk na
  obtain ⟨z,bill,choices⟩ := room t J ht nn
  obtain ⟨p₀,f,p₁,p₂,p₃⟩ := rates t J (8*τ^2) (A+D₁) nn (by positivity) (by positivity)
  obtain ⟨a₀,f₀,r₁,r₂,r₃,fee,decay⟩ := tune f
  rw [p₁] at r₁
  rw [p₂] at r₂
  obtain ⟨σ₀,θ₀,pσ,pθ,ok⟩ := joint_levels moves buffer bill choices f₀ hs hh ratio pk r₂.ge nest
  refine ⟨a₀,r₁,r₂,r₃.trans p₃,fee,decay,σ₀,θ₀,pσ,pθ,?_⟩
  intro σ hσ low₁ θ hθ low₂ D hD large E hE
  apply (ok σ hσ low₁ θ hθ low₂ D hD large E hE).mono
  rintro k ⟨g,delay,stop,joint,cfg⟩
  exact ⟨g,delay,stop,joint,L,z,η,ξ,cfg⟩

#print axioms joint_plan

end Chosen

end YMCS.Level.PureGuard
