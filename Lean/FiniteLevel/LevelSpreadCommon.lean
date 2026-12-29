import LevelSpreadMotion
/-!
# One fine gauge works simultaneously on the accepted input support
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
def SharedFrame (W : Comparison.Window l M) (t s ρ : ℝ) :=
  ∀ V ∈ Noise.region M s, ∃ f : Frames (fine l M), ∀ Y, W.cut.K t Y V ≠ 0 →
    Small ρ (rotate f (Vacuum.project l M Y))

theorem common {r₀ : ℝ} (core : Kinetic E a b c r w) (root : Rooted E c α K) (ha : 0 < α)
    (physical : Physical E W σ t δ) (hh : 0 < t) (hd : 0 ≤ δ)
    (p : σ ≤ c) (inside : Inside h σ)
    (moves : Moves u₀ (ρ/4)) (hr : 0 < ρ) (low : K*δ < u₀)
    (guards : Guards (trimTube W h) ε s r₀)
    (small : SmallFrames (ρ/2) (Joint.outer ε) (fine l M)) (q : ℝ) :
    SharedFrame (trimTube W h) q s ρ := by
  intro V hv
  by_cases ex : ∃ Z, (trimTube W h).cut.K q Z V ≠ 0
  · obtain ⟨Z,hz⟩ := ex
    obtain ⟨g,v,light,eq⟩ := (member hz).2
    have hg : Small σ (rotate g V) := eq ▸ inside light
    have ss (Y) (j : (trimTube W h).cut.K q Y V ≠ 0) :=
      close core root ha physical hh hd p hg moves (by positivity) low j
    obtain ⟨f,hf⟩ := small Z (Joint.support guards hv hz)
    let R := f * (frame l M Z)⁻¹
    have fr : rotate R (Vacuum.project l M Z) = rotate f Z := by
      funext e
      simp [R,Vacuum.project,rotate,_root_.mul_inv_rev,mul_assoc]
    refine ⟨R,?_⟩
    intro Y hy e
    have dd : op.d (rotate R (Vacuum.project l M Y) e) (rotate R (Vacuum.project l M Z) e)
        < ρ/2 := by
      rw [frame_d,← frame_d (Slice.expand l M g)]
      refine (op.triangle _ (E.center (rotate g V) e) _).trans_lt ?_
      have k := ss Z hz e
      exact (add_lt_add (ss Y hy e) ((norm_sub_rev _ _).trans_lt k)).trans_eq (by ring)
    rw [← fr] at hf
    exact (op.triangle _ _ _).trans_lt ((add_lt_add dd (hf e)).trans_eq (add_halves _))
  exact ⟨1,fun Y hy => (ex ⟨Y,hy⟩).elim⟩

#print axioms common

end Spread

end YMCS.Level.PureGuard
