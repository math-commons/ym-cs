import LevelPureOrigin
/-!
# A depth dependent outer tail budget with no recutting of intermediate laws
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

def Quiet (l : ℕ+) (x y : ℝ) : ℕ → Shape → ℝ → Prop
  | 0, _, _ => True
  | n+1, M, β => (Noise.law M β).real (failure M x) ≤ y ∧
      Quiet l x y n (fine l M) (l.val*β)

def Budget (l : ℕ+) (n : ℕ) (M : Shape) (β : ℝ) (k : ℤ) (q x y : ℝ) (I : Laws M) :=
  ‖asDensity (observed l 1 k n β M) - asDensity I‖ + outside q I ≤
    outside x (origin l n M β k) + n*y*(origin l n M β k).mass

theorem Budget.advance {q u x y : ℝ} {J : Laws (fine l M)}
    (past : Budget l n (fine l M) β k u x y J)
    (mass : J.mass ≤ (origin l n (fine l M) β k).mass)
    (guard : Guards W a s r) (xu : x ≤ u) (ur : u ≤ r)
    (fee : (coarseLimit l u u)^2/2 ≤ q) (hb : 0 < β/l.val)
    (spike : (Noise.law M (β/l.val)).real (failure M x) ≤ y) :
    Budget l (n+1) M (β/l.val) k q x y (J.out W.cut hb.le) := by
  have e : (l.val:ℝ) * (β/l.val) = β :=
    mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
  have z : failure M u ⊆ failure M x := by
    rintro Z ⟨e,h⟩
    exact ⟨e,xu.trans_lt h⟩
  have p := (measureReal_mono (μ:=Noise.law M (β/l.val)) z).trans spike
  have f := forward_one guard ur fee J hb.le
  have nn : 0 ≤ J.mass := integral_nonneg fun _ => norm_nonneg _
  have a := mul_le_mul p mass nn (measureReal_nonneg.trans p)
  unfold Budget at *
  rw [observed,e,origin_step l M n β k (outside x),origin_step l M n β k Laws.mass,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,← add_assoc]
  have m := onward hb (observed l 1 k n β (fine l M)) J
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
    (asDensity (J.out (Cut.whole l M) hb.le)) _) le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add m f).trans ?_
  rw [← add_assoc]
  exact add_le_add past a

#print axioms Budget.advance

end YMCS.Level.PureGuard
