import LevelReturnCommon
/-!
# Separate the comparison annulus from the boundary of the physical window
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
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}

theorem Back.reframe (f : Back W h d) (bd : b₁ < d)
    (c : Noise.region M s ⊆ tube M (rad h b₁))
    (end₀ : Reaches h ((4*u₀)^2/2) (b₁+1))
    (nest : s ≤ (4*u₀)^2/2) (e : Guards W a s r) : Guards W u₀ s r := by
  obtain ⟨g,j,lo,mid,_,ac⟩ := e
  let z : Screen l M := {
    small := g.small
    large := g.large
    beyond := Noise.region (fine l M) ((4*u₀)^2/2)
    accept := g.accept
    fail := g.fail
    inside := g.inside
    forward := g.forward
    room := by
      rw [mid]
      exact fun _ v i x y => (v i x y).trans nest
    out := by
      intro U Z k
      rw [ac] at k
      exact end₀ _ (f.step U _ k.1 b₁ bd (c k.2)) }
  exact ⟨z,⟨j.lo,j.mid,borel _ _,j.branch,j.spike,j.bad⟩,lo,mid,rfl,ac⟩

theorem reaches_later (z : 0 < h) (a₀ : Reaches h s d) (t : d ≤ n) : Reaches h s n :=
  fun M => (tube_mono (rad_anti z t)).trans (a₀ M)

theorem covered_smaller (c : Covers m s h) (i : m ≤ n) (p₀ : u₀ ≤ s) :
    Covers n u₀ h := by
  intro M y U j
  exact c M (fun z => i.trans (y z)) (fun k x v => (j k x v).trans p₀)

structure Buffered (P : Plan l 1) (a h s δ p w r u₀ : ℝ) (d m : ℕ) : Prop where
  choice : Choice P a h s δ p w r d m
  pos : 0 < u₀
  smaller : u₀ ≤ a
  room : Covers m ((4*(2*u₀))^2/2) h
  inner : ∀ {M : Shape} {W : Comparison.Window l M}, Tall m M →
    Back W h d → Guards W a s r → Guards W u₀ s r

#print axioms Back.reframe
#print axioms reaches_later

end YMCS.Level.PureGuard
