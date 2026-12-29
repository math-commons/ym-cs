import LevelReturnRates
/-!
# Local hypotheses on the actual accepted integral and annular densities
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

def admitted (W : Comparison.Window l M) (s t : ℝ) (I : Laws (fine l M)) :=
  ∫ u, ‖(event W s).indicator (Guard.base I.a) u‖
    ∂(prior (fine l M)).prod (Noise.law M t)

def Removal (a r : ℝ) (b₀ k : ℕ) (z q v : ℝ) (x : Record) :=
  Patch.Descent (Noise.region x.shape ((4*a)^2/2) \ Noise.region x.shape r)
    x.law b₀ z x.coupling k q v

def Phase (W : Comparison.Window l M) (s t : ℝ) (I : Laws (fine l M)) (ht : 0 ≤ t)
    (price : ℝ) :=
  ∃ f : Contour.Fiber, f.Control ∧ (capLaw s (I.out W.cut ht)).mass = f.signed ∧
    admitted W s t I = f.positive ∧ f.θ*f.V ≤ price

def PhaseTest (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) (price : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht.le⟩ →
      Phase (trimTube W h) s (β/l.val) I ht.le price

def Analyzed (D : Data) (i : ℕ) (price : ℝ) :=
  ∃ f : Contour.Fiber, f.Control ∧ D.T (i+1) = f.signed ∧
    Contour.Transition D i f ∧ f.θ*f.V ≤ price

theorem phase_step {t' : ℝ} {I : Laws (fine l M)} {D : Data} {g₀ : Screen l M}
    (gd : Noise.Local g₀ r t t' I D i)
    (a₀ : g₀.accept = event W s) (b₁ : g₀.large = Noise.region (fine l M) s)
    (z₀ : (capLaw s I).trace = D.Z i)
    (z₁ : (capLaw s (I.out W.cut gd.pos)).trace = D.Z (i+1))
    (m₀ : (capLaw s I).mass = D.T i)
    (m₁ : (capLaw s (I.out W.cut gd.pos)).mass = D.T (i+1))
    (ph : Phase W s t I gd.pos v) : Analyzed D i v := by
  obtain ⟨f,k,y,p,small⟩ := ph
  obtain ⟨b,c⟩ := real_step gd.toRegular a₀ b₁ I gd.pos
  refine ⟨f,k,m₁.symm.trans y,gd.scalar (b ▸ z₀) (c ▸ z₁) (b ▸ m₀) ?_,small⟩
  rw [a₀]
  exact p

#print axioms phase_step

end YMCS.Level.PureGuard
