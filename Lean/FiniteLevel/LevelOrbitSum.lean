import LevelOrbitPatch
/-!
# Replacing all source sites one by one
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
def cost (U V : Field M) (t r : ℝ) (n : ℕ) (x : Site M) :=
  2*Tent.bound (t/24) r n (charge U x (t/24)) + 2*bill U V x t

theorem telescope {s₀ : ℝ} (margin : Margin r q (3*s₀)) (rad : Radius ρ h s₀)
    (live : Live I F (3*s₀)) (inv : Slice.Admitted I.a) (rep : Represents F G ρ (3*s₀))
    (hy : 0 < ρ) (ht : 0 < t) (hk : 0 ≤ K) (row : pays ht.le K G)
    (wide : ∀ i, 4*n ≤ (M i).val) (u : Small r U) (v : Small r V) :
    |F U - F V| ≤ costAt ρ t * (∑ x, cost U V t r n x) * K := by
  have ha : 0 < t/24 := by positivity
  have inc (x : Site M) (s : Finset (Site M)) :
      |F (patch U V s) - F (patch U V (insert x s))| ≤ costAt ρ t * cost U V t r n x * K := by
    obtain ⟨g,sm,j⟩ := Tent.adapted ha margin.pos u x wide
    have z : Local (rotate g U) x t (Tent.bound (t/24) r n (charge U x (t/24))) := by
      rw [show 12*(t/24) = t/2 by ring] at j
      exact j
    refine step margin rad live inv rep hy ht hk row u sm (patch_small u v _)
      (patch_small u v _) ?_ (local_patch z V _) (local_patch z V _) ?_
    · exact fun e he => by simp [patch,he]
    · have b₀ := target_nn ha (charge_nn U x (t/24)) r n
      have c := bill_nn U V x t
      unfold cost Tent.bound
      positivity
  have part (s : Finset (Site M)) :
      |F U - F (patch U V s)| ≤ costAt ρ t * (∑ x ∈ s, cost U V t r n x) * K := by
    induction s using Finset.induction_on with
    | empty => simp [show patch U V ∅ = U by funext e; simp [patch]]
    | @insert x s hx ih =>
      rw [sum_insert hx]
      exact (abs_sub_le _ (F (patch U V s)) _).trans ((add_le_add ih (inc x s)).trans_eq (by ring))
  simpa only [show patch U V univ = V by funext e; simp [patch]] using part univ

#print axioms telescope

end Orbit

end YMCS.Level.PureGuard
