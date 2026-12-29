import LevelSpreadSum
/-!
# One center controls the whole accepted fiber
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
open YMCS.Level.Noise YMCS.Ward.Path
variable {P : Plan l 1} {β δ s h t w r u₀ σ α K ρ : ℝ} {A : Field (fine l M) → ℝ}
  {W : Comparison.Window l M} {E : Branch l M β 1 A}
  {g : Frames M} {Z : Field (fine l M)} {d : ℕ}
lemma member (active : (trimTube W h).cut.K t Y V ≠ 0) :
    (Vacuum.project l M Y,V) ∈ W.region ∧ V ∈ tube M h := by
  by_contra q
  have v : (Vacuum.project l M Y,V) ∉ (trimTube W h).region := q
  exact active (by simp only [Cut.K,Comparison.Window.cut,Set.indicator_of_notMem v,mul_zero])

def Moves (u ρ : ℝ) :=
  ∀ x : Colour.Triple, ‖x‖ < u → op.d (Colour.move x) 1 < ρ

theorem offset_small (moves : Moves u₀ ρ) (hr : 0 < ρ)
    (Y : Field (fine l M)) {X : Space2 l M} (hx : Slice.Box u₀ X)
    (e : Site (fine l M) × Axis) :
    op.d (displace l M Y X.ofLp e) (Y e) < ρ := by
  unfold displace
  split
  next => rwa [op.zero]
  next k =>
    simpa only [one_mul] using
      (show op.d (Colour.move (X ⟨e,k⟩) * Y e) (1*Y e) < ρ by
        rw [op.right]; exact moves _ (hx _))

theorem close (core : Kinetic E a b c r w) (root : Rooted E c α K) (ha : 0 < α)
    (physical : Physical E W σ t δ) (hh : 0 < t) (hd : 0 ≤ δ)
    (p : σ ≤ c) (hg : Small σ (rotate g V))
    (moves : Moves u₀ ρ) (hr : 0 < ρ) (low : K*δ < u₀)
    (active : (trimTube W h).cut.K s Y V ≠ 0) (e : Site (fine l M) × Axis) :
    op.d (rotate (Slice.expand l M g) (Vacuum.project l M Y) e)
        (E.center (rotate g V) e) < ρ := by
  have k := small_mono hg p
  have tr := rotate_tree (on_project l M Y) g
  have w₀ := (W.frames g _ _ (on_project l M Y)).mpr (member active).1
  obtain ⟨F,_⟩ := (core.matched.2.2.1 _ k).2
  obtain ⟨X,z,eq⟩ := recover (physical _ hg F) tr w₀
  unfold Comparison.displaced at eq
  rw [← eq]
  exact offset_small moves hr _ (X:=offset F t X)
    (fun j => (bounded_offset (root _ k F) ha hh hd z j).trans_lt low) e

#print axioms close

end Spread

end YMCS.Level.PureGuard
