import LevelPurePlan
/-!
# A uniform core, forward threshold and high radius before all depths and couplings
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

variable {P : Plan l τ} {C : Schur.Cov (fine l M)} {B : Branch l M β τ A}
  {n : ℕ} {G : Dens (fine l M)} {F : Dens M}

abbrev KernelAt (P : Plan l τ) (n : ℕ) (G : Dens (fine l M)) (F : Dens M)
    (B : Branch l M β τ A) (E : Branch l M β τ (candidate n P.t β A G)) :=
  AtCore B (candidate n P.t β A G) (candidate (n+1) P.t (β/l.val) B.output F)
    E P.q P.m P.H (P.s/4) P.fee

structure Room (P : Plan l τ) (a δ p w : ℝ) : Prop where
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
    ∃ E W, KernelAt P n G F B E ∧ Physical E W p t δ ∧ Fits W p w a

theorem room (P : Plan l τ) (hl : 2 ≤ l.val) (ht : 0 < τ) (ha : 0 < a) :
    ∃ upper : ℝ, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper → ∃ p w, Room P a δ p w := by
  have c := P.core
  have rate : 0 < P.s/4 := div_pos c.rate (by norm_num)
  obtain ⟨α,L,i,j,roots⟩ := choose_root l c.lower c.upper rate (abs_nonneg P.fee)
  obtain ⟨d,x,h⟩ := move_box ha
  refine ⟨min 1 (d/2) / L,by positivity,?_⟩
  intro δ hd top
  obtain ⟨b,y,f⟩ := entry_cost L P.fee j hd
  obtain ⟨w,z,log⟩ := chord_exists y
  have bnd := le_min_iff.mp ((le_div_iff₀' j).mp top)
  obtain ⟨u,v,small⟩ := proxy_size hl ht c.rate c.cost c.width c.pos
    (lt_min (half_pos z) (half_pos ha))
  let p := min u (P.q/2)
  have hp : 0 < p := lt_min v (half_pos c.pos)
  have pq : p < P.q := (min_le_right _ _).trans_lt (half_lt_self c.pos)
  refine ⟨p,w,hp,z,hd,pq,?_⟩
  intro M β C A n G F B prev post t pt
  obtain ⟨E,k⟩ := fixed_center (B:=B) c prev post
  have rt := roots (positive_moment k.kinetic)
  obtain ⟨W,o⟩ := actual k.kinetic c.lower c.upper rt i pt hd.le bnd.1 hp pq
  refine ⟨E,W,k,o,o.fits k.kinetic rate.le rt i pt hd.le pq.le j.le y.le log f ?_ ?_⟩
  · exact fun V b => small (Route.ends P.hr P.hw prev).1 (c.disk prev) k V
      (small_mono b (min_le_left _ _))
  · intro U g Y e
    exact h g (Y:=Y) (fun j => (e j).trans_lt (bnd.2.trans_lt (half_lt_self x)))

#print axioms room

end YMCS.Level.PureGuard
