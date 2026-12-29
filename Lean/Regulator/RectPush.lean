import RectPoint
import RectMatch
import RectEach
import RectShell
import RectTrack
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm
variable (a₀ : Rect M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)


variable {W₁ : Comparison.Window l N}
  (win : Returns E W₀ t c ε δ) (wide : Returns E' W₁ t c ε δ)
  (pc : 0 < c)
  (ce : ∀ᶠ V in 𝓝 (1 : Field M), E'.center (a₀.copy V) = (a₀.finer l).copy (E.center V))
  (dc : (a₀.finer l).restricts P P') (dr : (a₀.finer l).periodic P')


open YMCS.SignedCover.TiltDisk
variable {J : Laws (fine l M)} {J' : Laws (fine l N)} {η γ K cost r : ℝ}
  {m₀ : ℕ} {ξ : ℂ}
  (one : ChartFor τ t c ε δ η (normalizedAction β P) E.center J W₀)
  (two : ChartFor τ t c ε δ η (normalizedAction β P') E'.center J' W₁)
  (rows : Prices E' t c γ K)
  (even : ∀ g : Translation a₀, Turns (g.finer l) t c J')

structure Fits (l : ℕ+) (a : Rect M N) (m : ℕ) (η γ K R r cost : ℝ) : Prop where
  separation : PerSite η m R r (count N) a.degree (Fintype.card (Free l N)) (Fintype.card (Free l M))
  raw : (Fintype.card (Free l N)*(K*highShell l (γ/2)*exp (-(γ*m/2))))/2 + cost ≤ count N*exp (-(8*r))

include baseReg fullReg win wide pc ce dc dr one two rows even in
theorem push_forward (height : Tall m₀ M) (he : 0 < ε) (hd : 0 < δ)
    (hs : 0 ≤ heat τ ε) (e₀ : 0 ≤ η) (g₀ : 0 < γ) (k₀ : 0 ≤ K)
    (fit : Fits l a₀ m₀ η γ K (δ/ε) r cost)
    (j : LawIndex)
    (old : Track (a₀.finer l) t c (component J j) (component J' j) ξ cost) :
    Track a₀ t c (component (J.out W₀.cut hs) j) (component (J'.out W₁.cut hs) j)
      ξ (count N*exp (-r)) := by
  obtain ⟨E₀,ce₀,eq₀⟩ := old
  obtain ⟨U,cU,ret⟩ := one.returnMap
  obtain ⟨H,h₁,w₁⟩ := one.signedFamily j (selfCover l M) (fun _ _ => rfl)
  obtain ⟨L,h₂,w₂⟩ := two.signedFamily j (a₀.geometry l height) (fun _ _ => rfl)
  let z₀ : ↥(Gibbs.box (E := Colour.Triple) (Free l M) (δ/ε)) :=
    ⟨0,Gibbs.origin _ (div_pos hd he).le⟩
  let v := pulledBox (c := c) a₀
  let d (u : AngleBox M c) :=
    ((-(a₀.degree*logHess E t u - logHess E' t (v u))/2:ℝ):ℂ)
  have cv : Continuous v := pulled_cont a₀
  have cd : Continuous d := Complex.continuous_ofReal.comp
    (((continuous_const.mul (logHess_cont baseReg win)).sub
      ((logHess_cont fullReg wide).comp cv)).neg.div_const _)
  refine ⟨fun u => (d u + E₀ (U (u,z₀))) + ((a₀.degree:ℂ)*H u - L (v u)),?_,?_⟩
  · exact (cd.add (ce₀.comp (cU.comp (continuous_id.prodMk continuous_const)))).add
      ((continuous_const.mul h₁).sub (h₂.comp cv))
  intro u
  have hu := u.property
  obtain ⟨e,w⟩ := align_window a₀ baseReg fullReg win wide pc ce dc dr hu
  obtain ⟨F,u₀,_,_⟩ := one.reads u.val hu
  have z := at_point fullReg two rows j ((pull_norm a₀ u.val).trans hu)
    (a₀.geometry l height) (w₂ (v u))
  rw [pull_exp,e] at z
  obtain ⟨G,r',u₁,ad',inc',y'⟩ := z
  obtain ⟨_,_,b₀,h'⟩ := baseReg
  have f' := (h' _ (hu.trans_lt b₀)).2.2 F
  rw [← f',← r'] at w
  have a := Forest.component_admitted one.regular j
  have b := Forest.component_admitted two.regular j
  rw [Forest.component_out,Forest.component_out]
  have eqd : d u = ((-(a₀.degree*log (LinearMap.det F.op) -
      log (LinearMap.det G.op))/2:ℝ):ℂ) := by
    rw [f',r']
    rfl
  dsimp only
  rw [eqd]
  refine a₀.each F G w.1 w.2 he (div_pos hd he) height e₀ a b u₀ u₁
    (w₁ u F) inc' (fun g x hx => even g j _ (ad' x hx)) fit.separation
    (a₀.log_shell F G w.1 height g₀ k₀ y') fit.raw
    (W := fun x => E₀ (U (u,x))) (ce₀.comp (cU.comp (continuous_const.prodMk continuous_id)))
    (fun x => (eq₀ _).1) ?_
  intro x
  have y := logged_orbit (a₀ := a₀.finer l) a b (ret u x F) (eq₀ _).2
  rwa [a₀.finer_degree] at y

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
