import LevelSeedFirst
/-!
# One output radius for the first kernel on all tori
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Seed
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
def Room (P : Plan l 1) (h b y : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {G : Dens (fine l M)} {F : Dens M}
    {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)},
    P.Has 0 (fine l M) β C A G → KernelAt P 0 G F B E →
      ∀ x : Space M, ‖x‖ ≤ h/2 → Small P.q (lift x) ∧
        Small b (lift x) ∧ Small y (E.center (lift x))

theorem uniform (P : Plan l 1) (hl : 2 ≤ l.val) {b y : ℝ} (g : 0 < b) (d : 0 < y) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → Room P h b y := by
  have c := P.core
  obtain ⟨u,v,sm⟩ := proxy_size hl one_pos c.rate c.cost c.width c.pos d
  obtain ⟨h₀,p,t⟩ := PureGuard.inside (lt_min c.pos (lt_min g v))
  refine ⟨h₀,p,?_⟩
  intro h a w M β A C G F B E prev k x hx
  have z := t (hx.trans ((half_le_self a.le).trans w))
  exact ⟨small_mono z (min_le_left _ _),small_mono z ((min_le_right _ _).trans
    (min_le_left _ _)),sm (Route.ends P.hr P.hw prev).1 (c.disk prev) k _
      (small_mono z ((min_le_right _ _).trans (min_le_right _ _)))⟩

#print axioms uniform

end Seed

end YMCS.Level.PureGuard
