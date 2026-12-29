import ReplicaTrial
/-!
# Uniform choice of a finite level with the two-copy reading criterion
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
namespace Charts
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
open Joint
theorem replica_test :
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
                ∀ D, 0 < D → 8*θ ≤ D*t →
                  ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
                    Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
                    Joined g s h σ d ∧ ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
                    ∃ trial : Trial l k, Shared trial V ∧
                      ((∃ᶠ n in atTop, ReplicaTest g P a h s δ p w r d ht J ρ σ n) →
                       Constructed k ∧ (trial.sees → GapAt k (2*k))) := by
  obtain ⟨ε,he⟩ := Source.threshold
  obtain ⟨L₀,D₁,_,start⟩ := joint_plan
  obtain ⟨tMax,ρMax,JMin,pt₀,pρ,pJ,ini⟩ := SignedInput.origin
  refine ⟨L₀,tMax,ρMax,JMin,pt₀,pρ,pJ,?_⟩
  intro l odd big high₀
  obtain ⟨P,plan⟩ := start l odd big high₀
  obtain ⟨h₂,upper₃,hp₂,v₃,set⟩ := Seed.ready P (by omega) he.pos
  refine ⟨P,?_⟩
  intro a ρ ha hy hρ
  obtain ⟨h₁,κ,hp,hk,charts⟩ := plan a ρ ha hy
  refine ⟨min (min h₁ (ρ/2)) (min h₂ P.y),lt_min (lt_min hp (half_pos hy)) (lt_min hp₂ P.core.width),?_⟩
  intro h hh small t J ht rate price₀
  obtain ⟨part,other⟩ := le_min_iff.mp small
  obtain ⟨fine,dom⟩ := le_min_iff.mp other
  obtain ⟨h₀,half⟩ := le_min_iff.mp part
  obtain ⟨b,m₂,s₀,upper₄,pb,sub,pc,v₄,extra⟩ :=
    prepare P (by omega) he.pos ht hh dom hy (half.trans (half_le_self hy.le)) J
  obtain ⟨ρ₀,w₁,q₁,sz⟩ := Orbit.sizes hy hh half
  obtain ⟨m₁,limit₁,upper₁,l₁,v₁,common⟩ := Spread.select P (half_pos sz.room.pos)
  obtain ⟨limit₂,l₂,enter⟩ := charts h hh h₀
  refine ⟨min limit₁ limit₂,lt_min l₁ l₂,?_⟩
  intro u₀ hu u
  obtain ⟨u₁,u₂⟩ := le_min_iff.mp u
  obtain ⟨e,pe,cuts⟩ := enter u₀ hu u₂
  refine ⟨min e s₀,lt_min pe pc,?_⟩
  intro s hs sg
  obtain ⟨se,sc⟩ := le_min_iff.mp sg
  obtain ⟨d,upper₂,v₂,choose⟩ := cuts s hs se
  refine ⟨d,min (min upper₁ upper₂) (min upper₃ upper₄),lt_min (lt_min v₁ v₂) (lt_min v₃ v₄),?_⟩
  intro δ hd small₀
  obtain ⟨small₁,small₂⟩ := le_min_iff.mp small₀
  obtain ⟨δ₃,δ₄⟩ := le_min_iff.mp small₂
  obtain ⟨δ₁,δ₂⟩ := le_min_iff.mp small₁
  obtain ⟨K₁,g₁,seed⟩ := set δ hd δ₃
  obtain ⟨p,w,r,m,c,get⟩ := choose δ hd δ₂
  refine ⟨p,w,r,m,c,?_⟩
  obtain ⟨K,θ₁,K₀,pθ₁,pay⟩ := extra δ hd δ₄
  have hj := pJ.trans price₀
  have start₀ : ModeTest.First ht J ρ h :=
    fun β k => ini ht rate hy hρ (half.trans (half_le_self hy.le)) price₀ β k
  obtain ⟨τ,pt,spend,paid⟩ := Source.ample l (Orbit.constant ρ t w₁ J) (max K K₁) he.pos hk
  obtain ⟨p₀,hκ,_,price,fee,decay,σ₀,θ₀,pσ,pθ,levels⟩ := get t J τ 1 ht hj pt zero_le_one
  refine ⟨σ₀,min θ₀ θ₁,pσ,lt_min pθ pθ₁,?_⟩
  intro σ hs₁ cost θ hθ tiny₀ D hD top
  obtain ⟨tiny,tight⟩ := le_min_iff.mp tiny₀
  apply ((((levels σ hs₁ cost θ hθ tiny D hD top 1 one_pos).and_eventually
    (((high (max (max m m₁) m₂) hD hθ).and (Tent.protect (l:=l) hθ hD top)).and
      (Orbit.ready (D:=D) (l:=l) hθ))).and_eventually ((eventually_ge_atTop 16).and (Level.covered.and (Probe.Replica.uniform l hD hθ hs₁))))).mono
  rintro k ⟨⟨⟨γ,delay,stop,joint,L,z,η,ξ,cfg⟩,⟨tall,safe⟩,rd⟩,k₀,w₀,ready₀⟩
  obtain ⟨height,period⟩ := max_le_iff.mp tall
  have src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀ :=
    ⟨rd γ,safe γ,big,height,c,sz,common _ _ hu u₁ hd δ₁,by rw [hκ]; exact spend,price,pt,hj⟩
  exact ⟨γ,delay,stop,joint,replica_trial k₀ w₀ cfg joint fee decay (pay γ tight period s hs sc) src start₀ he K₀ g₁ paid hd (ready₀ γ)
    (seed b pb (sub.trans fine) k (by have := γ.level; omega))⟩

#print axioms replica_test

end Charts

end YMCS.Level.PureGuard



