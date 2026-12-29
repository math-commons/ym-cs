import LevelReturnMesh
/-!
# Calibrate the actual delay and angular sets at any stopping time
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

def clockAt (l : ℕ+) (d : ℕ) (σ : ℝ) (X : ℕ → Record) (i : ℕ) :=
  σ*(X i).coupling / (l.val:ℝ)^d

lemma reset (l : ℕ+) (d : ℕ) (σ : ℝ) (X : ℕ → Record) (i : ℕ) :
    (l.val:ℝ)^d * clockAt l d σ X i = σ*(X i).coupling :=
  mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast l.ne_zero))

structure Timing (l : ℕ+) (d n : ℕ) (σ : ℝ) (X : ℕ → Record) : Prop where
  large : ∀ i, i ≤ n → 4 ≤ clockAt l d σ X i
  cool : ∀ i, i < n → 2 * clockAt l d σ X (i+1) ≤ clockAt l d σ X i
  back : ∀ i, i < n → clockAt l d σ X (i+1-d) ≤ (l.val:ℝ)^d * clockAt l d σ X (i+1)

theorem Reel.timing (hl : 2 ≤ l.val) (hs : 0 < σ)
    (v : 4*(l.val:ℝ)^d ≤ speed g σ) (f : Reel P a h s δ p w r d n X)
    (y : AtMesh g.scheme R j (X n)) : Timing l d n σ X := by
  have e : g.scheme.ell = l.val := rfl
  have b (i : ℕ) (x : i ≤ n) := (f.mesh e y x).2
  have p₀ : 0 < (l.val:ℝ)^d := by positivity
  constructor
  · intro i x
    rw [clockAt,b i x,le_div_iff₀ p₀]
    exact v.trans (mul_le_mul_of_nonneg_left (scale e (Nat.zero_le _)) hs.le)
  · intro i x
    rw [clockAt,clockAt,b i x.le,b _ x,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ p₀.le
    rw [show n-i+j = n-(i+1)+j+1 by omega,← fine_beta e,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl : (2:ℝ) ≤ l.val) (positive _ _).le) hs.le
  · intro i x
    rw [reset,clockAt,b _ (by omega : i+1-d ≤ n),b _ x,div_le_iff₀ p₀,mul_comm _ ((l.val:ℝ)^d),
      mul_left_comm ((l.val:ℝ)^d),beta_grid e]
    exact mul_le_mul_of_nonneg_left (scale e (by omega)) hs.le

theorem Charged.initial (u : Charged s σ (X 0)) (d : ℕ) (l : ℕ+) :
    ‖(account s σ d X).original - (account s σ d X).Z 0‖ ≤
      exp (-4*(l.val:ℝ)^d*clockAt l d σ X 0) * (account s σ d X).T 0 := by
  rw [mul_assoc,reset,neg_mul]
  exact (trace_le_outside s _).trans u.2

#print axioms Reel.timing
#print axioms Charged.initial

end YMCS.Level.PureGuard
