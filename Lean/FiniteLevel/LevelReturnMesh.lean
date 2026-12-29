import LevelReturnProfile
/-!
# Place every intermediate signed law back on its thermal grid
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}

variable {S : Schedule}

def AtMesh (S : Schedule) (R : Shape3) (j : ℕ) (x : Record) :=
  x.shape = site S R j ∧ x.coupling = betaAt S j

lemma Passage.previous (e : S.ell = l.val) (f : Passage P a h s δ p w r d n x y)
    (u : AtMesh S R j y) : AtMesh S R (j+1) x := by
  cases f with
  | @push M β I A G F B E W core fiber fit guard back pos =>
    obtain ⟨m,t⟩ := u
    change M = _ at m
    change β / (l.val:ℝ) = _ at t
    refine ⟨?_,?_⟩
    · change fine l M = _
      rw [m,← fine_site e]
    · change β = _
      rw [← fine_beta e,← t,mul_div_cancel₀ _ (by exact_mod_cast l.ne_zero)]

theorem Reel.mesh (e : S.ell = l.val) (f : Reel P a h s δ p w r d n X)
    (end₀ : AtMesh S R j (X n)) (hi : i ≤ n) :
    AtMesh S R (n-i+j) (X i) := by
  induction hi using Nat.decreasingInduction with
  | self => simpa using end₀
  | of_succ i t ih =>
    rw [show n-i+j = n-(i+1)+j+1 by omega]
    exact (f i t).previous e ih

def account (s σ : ℝ) (d : ℕ) (X : ℕ → Record) : Data where
  M i := fullMass (X i)
  T i := capMass s (X i)
  Z i := capTrace s (X i)
  original := (X 0).law.trace
  h i := exp (-(8*σ*(X i).coupling))
  P _ := 1
  err _ := 0
  back i := i+1-d

lemma trace_le_outside (s : ℝ) (I : Laws M) :
    ‖I.trace - (capLaw s I).trace‖ ≤ outside s I := by
  rw [outside,← sub_density,density_mass]
  exact Laws.diff_trace _ _

theorem Recorded.original (e : S.ell = l.val) {J : Laws (site S R j)}
    (f : Recorded P a h s δ p w r d n (site S R j) (betaAt S j) K₀ J X) (σ : ℝ) :
    genuine S K₀ (n+j) R = (account s σ d X).original := by
  rw [← Level.shared e R j n K₀,Level.trace]
  change _ = (X 0).law.trace
  rw [f.1]
  rfl

#print axioms Reel.mesh
#print axioms Recorded.original

end YMCS.Level.PureGuard
