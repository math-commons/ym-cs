import LevelInnerBuffer
/-!
# Absolute prices only on the small comparison annulus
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

def PeakAt (u₀ r σ : ℝ) (x : Record) :=
  annulus u₀ r x.law ≤ exp (-(2*(8*σ)*x.coupling)) * fullMass x

def Surcharge (r σ : ℝ) (x y : Record) :=
  exp (-(2*(8*σ)*x.coupling)) +
    (Noise.law y.shape y.coupling).real (Noise.failure y.shape r) ≤
      exp (-(8*σ*x.coupling))

structure InnerRates (g : Grid D θ K₀ l.val) (s r σ u₀ : ℝ) (d m b₀ : ℕ) (z q v : ℝ) :
    Prop where
  ready : Ready g (s/2) σ
  bare : Ready g (r/2) (4*σ)
  pos : 0 < σ
  fast : 4*(l.val:ℝ)^d ≤ speed g σ
  height : m ≤ g.scheme.H
  noise : ∀ R, faces R ≤ 648 → ∀ j x y, AtMesh g.scheme R (j+1) x →
    AtMesh g.scheme R j y → Surcharge r σ x y
  inner : ∀ R, faces R ≤ 648 → ∀ j x, AtMesh g.scheme R j x →
    Removal u₀ r b₀ K₀ z q v x → PeakAt u₀ r σ x

theorem initial_peak (fund : InnerRates g s r σ u₀ d m b₀ z q v)
    (hr : 0 < r) (sz : faces R ≤ 648) (j n : ℕ) :
    PeakAt u₀ r σ (startRecord l n (site g.scheme R j) (betaAt g.scheme j) K₀) := by
  let I := origin l n (site g.scheme R j) (betaAt g.scheme j) (K₀:ℤ)
  have y := (annulus_le u₀ r I).trans (origin_bound fund.bare hr sz j n)
  refine y.trans_eq ?_
  change rate g.scheme (4*σ) (n+j) * I.mass =
    exp (-(2*(8*σ)*((l.val:ℝ)^n * betaAt g.scheme j))) * I.mass
  rw [rate,beta_grid (B:=g.scheme) (l:=l) rfl]
  ring_nf

theorem PeakAt.charge (e : PeakAt u₀ r σ x) (cost : Surcharge r σ x y) :
    annulus u₀ r x.law +
      (Noise.law y.shape y.coupling).real (failure y.shape r) * fullMass x ≤
      exp (-(8*σ*x.coupling)) * fullMass x := by
  refine (add_le_add e le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right cost (integral_nonneg fun _ => norm_nonneg _)

#print axioms initial_peak
#print axioms PeakAt.charge

end YMCS.Level.PureGuard
