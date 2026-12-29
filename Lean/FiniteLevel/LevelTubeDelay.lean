import LevelTubeRun
/-!
# Bounded-time return of integrated total variation to the true face cap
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

variable {i j t₀ : ℕ} {x y : Record}

lemma Passage.drop (p₀ : Passage P a h s δ p w r d i x y) :
    fullMass y ≤ fullMass x ∧ fullMass y = cropped y.law h ∧
    ∀ b, b < d → cropped y.law (rad h b) ≤ cropped x.law (rad h (b+1)) := by
  cases p₀ with
  | push B c u o gd z hb =>
    exact ⟨mass_drop _ _ hb.le,z.full _ hb.le,fun _ v => z.modulus _ hb.le v⟩

theorem Reel.crops (f : Reel P a h s δ p w r d n X) (e : i+j ≤ n) (z : t₀+j ≤ d) :
    cropped (X (i+j)).law (rad h t₀) ≤ cropped (X i).law (rad h (t₀+j)) := by
  induction j generalizing t₀ with
  | zero => exact le_rfl
  | succ j ih =>
    have y := (f (i+j) (by omega)).drop.2.2 t₀ (by omega)
    rw [show t₀+j.succ = t₀+1+j by omega]
    exact y.trans (ih (by omega) (by omega))

theorem Reel.late (f : Reel P a h s δ p w r d n X) (arr : Reaches h s d)
    (e : i+1 ≤ n) (v : d ≤ i+1) :
    fullMass (X (i+1)) ≤ capMass s (X (i+1-d)) := by
  have y := f.crops (i:=i+1-d) (j:=d) (t₀:=0) (by omega) (by omega)
  rw [Nat.sub_add_cancel v,Nat.zero_add,show rad h 0 = h by simp [rad]] at y
  rw [(f i e).drop.2.1]
  exact y.trans (restrict_mono _ _ _ (arr _))

theorem Reel.early (f : Reel P a h s δ p w r d n X) (v : i ≤ n) :
    fullMass (X i) ≤ fullMass (X 0) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (f i v).drop.1.trans (ih (by omega))

theorem Reel.delay (f : Reel P a h s δ p w r d n X) (arr : Reaches h s d)
    (start : fullMass (X 0) ≤ 2*capMass s (X 0)) (e : i < n) :
    fullMass (X (i+1)) ≤ 2*capMass s (X (i+1-d)) := by
  rcases le_total d (i+1) with v|v
  · have y := f.late arr e v
    have nn : 0 ≤ fullMass (X (i+1)) := integral_nonneg fun _ => norm_nonneg _
    linarith only [y,nn]
  rw [Nat.sub_eq_zero_of_le v]
  exact (f.early e).trans start

#print axioms Reel.crops
#print axioms Reel.late
#print axioms Reel.delay

end YMCS.Level.PureGuard
