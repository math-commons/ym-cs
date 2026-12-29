import LevelTubeChoice
/-!
# Restriction of signed mass on the two sides of an admission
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

variable {S T : Set (Field M)}

lemma restrict_mono (I : Laws M) (x : MeasurableSet S) (y : MeasurableSet T)
    (z : S ⊆ T) : (Noise.restrict I x).mass ≤ (Noise.restrict I y).mass := by
  refine integral_mono (I.ia.indicator x).norm (I.ia.indicator y).norm ?_
  intro V
  unfold Noise.restrict
  by_cases i : V ∈ S
  · simp only [Set.indicator_of_mem i,Set.indicator_of_mem (z i),le_refl]
  · simp only [Set.indicator_of_notMem i,norm_zero,norm_nonneg]

lemma restrict_le (I : Laws M) (x : MeasurableSet S) :
    (Noise.restrict I x).mass ≤ I.mass := by
  refine integral_mono (I.ia.indicator x).norm I.ia.norm ?_
  intro V
  unfold Noise.restrict
  by_cases i : V ∈ S
  · simp only [Set.indicator_of_mem i,le_refl]
  · simp only [Set.indicator_of_notMem i,norm_zero,norm_nonneg]

theorem restrict_input (I : Laws (fine l M)) (ht : 0 ≤ t)
    {B : Set (Field (fine l M))} (x : MeasurableSet S) (y : MeasurableSet B)
    (back : ∀ U V, W.cut.accept U V = 1 → V ∈ S → U ∈ B) :
    (Noise.restrict (I.out W.cut ht) x).mass ≤ (Noise.restrict I y).mass := by
  have eq : (Noise.restrict (I.out W.cut ht) x).a =
      (Noise.restrict ((Noise.restrict I y).out W.cut ht) x).a := by
    apply Set.indicator_congr
    intro V v
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    by_cases i : U ∈ B
    · simp only [Noise.restrict,Set.indicator_of_mem i]
    · have j : (project l M U,V) ∉ W.region := by
        intro u
        exact i (back U V (Set.indicator_of_mem u (fun _ => (1:ℝ))) v)
      simp only [Cut.K,Comparison.Window.cut,Set.indicator_of_notMem j,
        mul_zero,zero_smul]
  rw [← density_mass,density_eq eq,density_mass]
  exact (restrict_le _ x).trans (mass_drop _ _ _)

def cropped (I : Laws M) (h : ℝ) :=
  (Noise.restrict I (tube_compact M h).measurableSet).mass

theorem Back.modulus (f : Back W h d) (I : Laws (fine l M)) (ht : 0 ≤ t)
    (v : n < d) :
    cropped (I.out W.cut ht) (rad h n) ≤ cropped I (rad h (n+1)) :=
  restrict_input I ht _ _ (fun U V i => f.step U V i n v)

#print axioms restrict_input
#print axioms Back.modulus

end YMCS.Level.PureGuard
