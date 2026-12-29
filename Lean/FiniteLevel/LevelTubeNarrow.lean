import LevelTubeCover
/-!
# One physical window with both forward entry and backward contraction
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

structure Narrow (P : Plan l τ) (a δ p w h : ℝ) (d : ℕ) : Prop where
  pos : 0 < p
  width : 0 < w
  high : 0 < δ
  sub : p < P.q
  step : ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
    {A : Field (fine l M) → ℝ} {n : ℕ} {G : Dens (fine l M)} {F : Dens M}
    {B : Branch l M β τ A},
    P.Has n (fine l M) β C A G →
    P.Has (n+1) M (β/l.val) (Schur.step l M τ C) B.output F →
    ∀ t : ℝ, 0 < t →
    ∃ E W, KernelAt P n G F B E ∧ Physical E W (P.q/2) t δ ∧
      Physical E (trimTube W h) p t δ ∧ Fits (trimTube W h) p w a ∧ Back (trimTube W h) h d

theorem narrow {P : Plan l τ} (hl : 2 ≤ l.val) (ht : 0 < τ) (ha : 0 < a)
    (in₀ : Interior P a h) (d : ℕ) :
    ∃ upper : ℝ, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
      ∃ p w, Narrow P a δ p w h d := by
  obtain ⟨q,st,y₀⟩ := in₀.regular
  obtain ⟨v₀,m,bk⟩ := shrinking st y₀ in₀.pos d
  obtain ⟨t₀,l₀,low⟩ := from_link in₀.pos
  have c := P.core
  have rate : 0 < P.s/4 := div_pos c.rate (by norm_num)
  obtain ⟨α,L,i,j,roots⟩ := choose_root l c.lower c.upper rate (abs_nonneg P.fee)
  obtain ⟨d₀,x,h₀⟩ := move_box ha
  refine ⟨min 1 (min (d₀/2) (v₀/2)) / L,by positivity,?_⟩
  intro δ hd top
  obtain ⟨b,y,f⟩ := entry_cost L P.fee j hd
  obtain ⟨w,z,log⟩ := chord_exists y
  have bnd := le_min_iff.mp ((le_div_iff₀' j).mp top)
  obtain ⟨u,v,small⟩ := proxy_size hl ht c.rate c.cost c.width c.pos
    (lt_min (half_pos z) (half_pos ha))
  let p := min u (min t₀ (P.q/2))
  have hp : 0 < p := lt_min v (lt_min l₀ (half_pos c.pos))
  have pq : p ≤ P.q/2 := (min_le_right _ _).trans (min_le_right _ _)
  have pq' := half_lt_self c.pos
  refine ⟨p,w,hp,z,hd,pq.trans_lt pq',?_⟩
  intro M β C A n G F B prev post t pt
  obtain ⟨E,k⟩ := fixed_center (B:=B) c prev post
  have rt := roots (positive_moment k.kinetic)
  obtain ⟨W,o⟩ := actual k.kinetic c.lower c.upper rt i pt hd.le bnd.1 (half_pos c.pos) pq'
  have trimmed : Physical E (trimTube W h) p t δ := by
    intro V j Z
    obtain ⟨a₁,a₂,_⟩ := low (small_mono j ((min_le_right _ _).trans (min_le_left _ _)))
    exact trim_same (o V (small_mono j pq) Z) (tube_small a₁.le a₂)
  obtain ⟨d₁,d₂⟩ := le_min_iff.mp bnd.2
  refine ⟨E,W,k,o,trimmed,trimmed.fits k.kinetic rate.le rt i pt hd.le
    (pq.trans pq'.le) j.le y.le log f ?_ ?_,?_⟩
  · exact fun V b => small (Route.ends P.hr P.hw prev).1 (c.disk prev) k V
      (small_mono b (min_le_left _ _))
  · intro U g Y e
    exact h₀ g (Y:=Y) (fun j => (e j).trans_lt (d₁.trans_lt (half_lt_self x)))
  · exact physical_back bk in₀.pos in₀.core o k.kinetic rt i pt hd.le pq'.le
      (d₂.trans_lt (half_lt_self m)) (in₀.center prev (B:=B) (F:=F) k)

#print axioms narrow

end YMCS.Level.PureGuard
