import LevelCenterPlane
/-!
# A central floor and a common ceiling propagate to every required thermal box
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

lemma five_lower (d₀ : 0 ≤ deficit F) (hi : ∀ R, FiveBox.Boxes R → F R ≤ H)
    (lo : -H ≤ F big) (e : FiveBox.Boxes R) : -(15*H) ≤ F R := by
  have u₀ := hi little (by simp [FiveBox.Boxes])
  have u₁ := hi big (by simp [FiveBox.Boxes])
  have u₂ := hi triple (by simp [FiveBox.Boxes,Targets])
  have u₃ := hi sheet (by simp [FiveBox.Boxes,Targets])
  have u₄ := hi cube (by simp [FiveBox.Boxes,Targets])
  unfold deficit at d₀
  rcases e with rfl|rfl|rfl|rfl|rfl <;> linarith

lemma eight_lower (d₀ : 0 ≤ coverCost F) (hi : ∀ R, Eight R → F R ≤ H)
    (lo : -H ≤ F big) (e : Eight R) : -(79*H) ≤ F R := by
  have u₀ := hi little (by simp [Eight])
  have u₁ := hi big (by simp [Eight])
  have u₂ := hi (2,1,1) (by simp [Eight])
  have u₃ := hi (4,1,1) (by simp [Eight])
  have u₄ := hi (2,3,1) (by simp [Eight])
  have u₅ := hi (4,3,1) (by simp [Eight])
  have u₆ := hi (2,3,3) (by simp [Eight])
  have u₇ := hi (4,3,3) (by simp [Eight])
  unfold coverCost at d₀
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith

def Standard (Q : Shape3 → Prop) := Q = FiveBox.Boxes ∨ Q = Eight

lemma Standard.center {Q : Shape3 → Prop} (hq : Standard Q) : Q big := by
  rcases hq with rfl|rfl <;> simp [FiveBox.Boxes,Eight]

theorem Standard.lower {Q : Shape3 → Prop} (hq : Standard Q) (k j : ℕ)
    (hF : ∀ R, Q R → B.logs k j R ≤ F R + H)
    (hi : deficit F ≤ 0) (h₈ : coverCost F ≤ 0)
    (lo : F big - H ≤ B.logs k j big) (e : Q R) : F R - 79*H ≤ B.logs k j R := by
  let G : Logs := fun s => B.logs k j s - F s
  have y : ∀ R, Q R → G R ≤ H := fun R u => by unfold G; linarith only [hF R u]
  have a₁ : -H ≤ G big := by unfold G; linarith only [lo]
  have m₀ := y big hq.center
  suffices z₀ : -(79*H) ≤ G R by unfold G at z₀; linarith only [z₀]
  rcases hq with rfl|rfl
  · have b₁ := B.deficit_nonneg k j
    have t₀ : 0 ≤ deficit G := by
      unfold deficit at *
      unfold G
      linarith only [b₁,hi]
    linarith only [five_lower t₀ y a₁ e,m₀,a₁]
  have b₁ := cover_nonneg B k j
  have t₀ : 0 ≤ coverCost G := by
    unfold coverCost at *
    unfold G
    linarith only [b₁,h₈]
  exact eight_lower t₀ y a₁ e

#print axioms five_lower
#print axioms eight_lower
#print axioms Standard.lower

end YMCS.Level.PureGuard
