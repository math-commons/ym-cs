import LevelPurePass
/-!
# Forward control for tighter output caps with one copy of every error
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

theorem forward_one (u₀ : Guards W a s r) (h₀ : u ≤ r)
    (fee : (coarseLimit l u u)^2/2 ≤ q)
    (I : Laws (fine l M)) (h : 0 ≤ t) :
    ‖asDensity (I.out (Cut.whole l M) h) - asDensity (I.out W.cut h)‖ +
      outside q (I.out W.cut h) ≤ outside u I + (Noise.law M t).real (failure M u) * I.mass := by
  obtain ⟨g,k,b,_,_,c⟩ := u₀
  let y : Screen l M := {
    small := Noise.region (fine l M) u
    large := Set.univ
    beyond := Set.univ
    accept := event W q
    fail := failure M u
    inside := Set.subset_univ _
    out := fun _ _ _ => Set.mem_univ _
    room := Set.Subset.rfl
    forward := by
      intro X hx Z hz
      have x : X ∈ g.small := b ▸
        (show X ∈ Noise.region (fine l M) r from fun i j e => (hx i j e).trans h₀)
      have z : Z ∉ g.fail := by
        intro d
        obtain ⟨e,v⟩ := k.spike d
        exact hz ⟨e,h₀.trans_lt v⟩
      have v : (X,Z) ∈ event W s := c ▸ g.forward X x Z z
      exact ⟨v.1,fun i j e => ((low (U:=X) hz).coarse hx i j e).trans fee⟩ }
  have reg : Regular y u := ⟨borel _ _,MeasurableSet.univ,MeasurableSet.univ,
    event_meas W q,Set.Subset.rfl,failure_meas M u⟩
  have d := split_cost y reg (pass_meas W) (fun _ e => e.1)
    (fun _ _ => Set.mem_univ _) I h
  have whole : gate (cap_meas y reg.mid) = Cut.whole l M := by
    refine cuts fun X V => ?_
    simp [gate,YMCS.Contour.Guard.cap,y,Cut.whole]
  have eq : I.out (gate reg.branch) h = capLaw q (I.out W.cut h) := cap_out I h W q
  rw [whole,pass_exact,eq] at d
  rw [outside, outside_eq]
  exact d

#print axioms forward_one

end YMCS.Level.PureGuard
