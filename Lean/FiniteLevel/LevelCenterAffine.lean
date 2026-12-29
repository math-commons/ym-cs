import LevelCenterPay
/-!
# Affine thermal scales respect both center comparisons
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
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}

def baseline (L b : ℝ) (R : Shape3) := L + b * FiveBox.vol R

lemma baseline_five (L b : ℝ) : deficit (baseline L b) = 0 := by
  norm_num [deficit,baseline,FiveBox.vol,little,big,FiveBox.triple,FiveBox.sheet,FiveBox.cube]
  ring

lemma baseline_eight (L b : ℝ) : coverCost (baseline L b) = 0 := by
  norm_num [coverCost,baseline,FiveBox.vol,little,big]
  ring

def readings (s : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) (R : Shape3) :=
  Real.log ‖capTrace s (Y R n)‖

theorem Centered.shapes_test (u : Centered g Q s h σ d n Y F H)
    (count₀ : exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*K₀:ℕ):ℝ))
    (k₁ : Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*K₀))
    (k₂ : Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*K₀)) :
    ShapeTest g s h σ d n := by
  have v₀ : ∀ R, Q R → ReadAt g s h σ d n (readings s n Y) R :=
    fun R e => ⟨Y R,u.checked e,rfl⟩
  refine ⟨_,count₀,?_⟩
  rcases u.shapes with h₁|h₂
  · exact Or.inl ⟨k₁ h₁,h₁ ▸ v₀⟩
  exact Or.inr ⟨k₂ h₂,h₂ ▸ v₀⟩

#print axioms baseline_five
#print axioms baseline_eight
#print axioms Centered.shapes_test

end YMCS.Level.PureGuard
