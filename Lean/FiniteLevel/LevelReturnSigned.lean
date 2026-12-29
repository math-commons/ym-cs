import LevelReturnTrail
/-!
# Separate the terminal cancellation estimate from the shape calculation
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

def PriceAt (s σ : ℝ) (x : Record) :=
  capMass s x ≤ exp (2*(σ*x.coupling)) * ‖capTrace s x‖ ∧ capTrace s x ≠ 0

structure Checked (g : Grid D θ K₀ l.val) (R : Shape3) (s h σ : ℝ)
    (d n : ℕ) (X : ℕ → Record) : Prop where
  start : X 0 = startRecord l n (site g.scheme R 0) (betaAt g.scheme 0) K₀
  grid : ∀ i, i ≤ n → AtMesh g.scheme R (n-i) (X i)
  steps : ∀ i, i < n → Push l K₀ s σ i (X i) (X (i+1))
  first : Charged s σ (X 0)
  time : Timing l d n σ X
  source : genuine g.scheme K₀ n R = (account s σ d X).original
  scalar : ActualRoute l s h σ d n X
  price : PriceAt s σ (X n)

theorem Recorded.checked (c : Choice P a h s δ p w r d m)
    (fund : Funding g a s r σ d b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R 0) (betaAt g.scheme 0) K₀ J X)
    (rep : Removals a r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X)
    (price : PriceAt s σ (X n)) : Checked g R s h σ d n X := by
  have last : AtMesh g.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  exact ⟨f.1,fun i j => f.2.2.mesh (S:=g.scheme) rfl last j,
    f.2.2.pushes fund.repair sz last rep,(f.support c fund.ready sz).1,
    f.2.2.timing g.dil fund.pos fund.fast last,
    f.original (S:=g.scheme) rfl σ,f.route c fund sz rep ph,price⟩

theorem Checked.witness (f : Checked g R s h σ d n X) :
    Thermal.Witness (account s σ d X) n (clockAt l d σ X) ((l.val:ℝ)^d) := by
  refine ⟨Contour.Route.chain f.scalar,?_,f.price.2⟩
  rw [mul_assoc,reset]
  exact f.price.1

theorem Checked.logarithm (f : Checked g R s h σ d n X) :
    |g.scheme.logs K₀ n R - log ‖capTrace s (X n)‖| ≤
      2 * exp (-(2*speed g σ)) := by
  have u := f.witness.logarithm f.witness.price f.witness.terminal_ne
  have e := (f.grid n le_rfl).2
  rw [Nat.sub_self] at e
  rw [mul_assoc,reset,e,neg_mul] at u
  rw [Level.logs,f.source]
  exact u

#print axioms Recorded.checked
#print axioms Checked.witness
#print axioms Checked.logarithm

end YMCS.Level.PureGuard
