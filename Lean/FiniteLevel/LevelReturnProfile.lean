import LevelReturnIndex
/-!
# An actual nested variation profile for the compact return lemma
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

def profile (h : ℝ) (d : ℕ) (X : ℕ → Record) (i : ℕ) (x : ℝ) :=
  if x = 1 then fullMass (X i) else cropped (X i).law (rad h (indexAt d x))

lemma profile_one (h : ℝ) (d i : ℕ) (X : ℕ → Record) : profile h d X i 1 = fullMass (X i) :=
  if_pos rfl

lemma profile_bound (h : ℝ) (d i : ℕ) (X : ℕ → Record) (x : ℝ) :
    profile h d X i x ≤ fullMass (X i) := by
  unfold profile
  split
  · exact le_rfl
  · exact restrict_le _ _

lemma profile_cap (v : 0 < d) (e : Reaches h s d) (i : ℕ) (X : ℕ → Record)
    (k : r ≤ 1/4^d) : profile h d X i r ≤ capMass s (X i) := by
  have o := index_end k
  have j : r ≠ 1 := by
    rintro rfl
    rw [index_one] at o
    omega
  rw [profile,if_neg j,o]
  exact restrict_mono _ _ _ (e _)

lemma profile_step (hh : 0 < h) (v : 0 < d) (j : r ≤ 1)
    (e : Passage P a h s δ p w q d i (X i) (X (i+1))) :
    profile h d X (i+1) r ≤ profile h d X i (r/4) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have b : profile h (u+1) X (i+1) r =
      cropped (X (i+1)).law (rad h (indexAt (u+1) r)) := by
    unfold profile
    split
    next t => rw [t,index_one,rad,pow_zero,one_mul,e.drop.2.1]
    next => rfl
  rw [b,profile,if_neg (show r/4 ≠ 1 by linarith),index_next u j]
  have m := e.drop.2.2 (indexAt u r) (Nat.lt_succ_of_le (index_le u r))
  exact (restrict_mono _ _ _ (tube_mono (rad_anti hh (index_succ u r)))).trans m

theorem Choice.profile (c : Choice P a h s δ p w q d m)
    (f : Reel P a h s δ p w q d n X) (start : fullMass (X 0) ≤ 2 * capMass s (X 0)) :
    Contour.Return (profile h d X) (fun i => capMass s (X i)) n d 1 0 (1/4^d) := by
  refine ⟨zero_le_one,le_rfl,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · exact fun i _ _ _ k => profile_cap c.delay c.arrive i X k
  · exact fun r _ _ => (profile_bound _ _ _ _ r).trans start
  · exact fun _ _ => integral_nonneg fun _ => norm_nonneg _
  · intro i j r _ t
    rw [add_zero]
    exact profile_step c.space.pos c.delay t (f i j)

#print axioms profile_step
#print axioms Choice.profile

end YMCS.Level.PureGuard
