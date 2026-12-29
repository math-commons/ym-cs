import LevelOrbitScale
/-!
# Uniform compensation of the growing fine coupling by the period error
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
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {D θ τ σ w p δ₀ u₀ : ℝ} {γ : Grid D θ k l.val} {R : Shape3}
  {j i₀ m₀ z₀ d₀ : ℕ} {X : ℕ → Record} {P : Plan l 1} {p₀ : PhaseConstants}
def Wide (t : ℝ) (x : Record) :=
  ∃ n : ℕ, (∀ i, 4*n ≤ (x.shape i).val) ∧ x.coupling * exp (-(t/2*n)) ≤ 1

lemma widths {B : Schedule} (r : Shape3) (j : ℕ) :
    Tall (B.count j) (site B r j) := by
  have a (n : ℕ) : B.count j ≤ (B.side j n).val :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  intro i
  fin_cases i <;> exact a _

theorem Ready.mesh (rd : Ready γ) (safe : Tent.Protected γ t) (hl : 32 ≤ l.val)
    {x : Record} (e : AtMesh γ.scheme R j x) (hi : 0 < j) :
    Wide t x := by
  obtain ⟨n,hN,hk⟩ := safe
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := γ.level; omega)
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp pos] at hk
  let L := l.val^j
  have sz : 8 ≤ (L:ℝ) := by
    have a₀ : l.val ≤ L := le_self_pow₀ (by omega) (by omega)
    exact_mod_cast (show 8 ≤ L by omega)
  refine ⟨n*L,?_,?_⟩
  · rw [e.1]
    intro i
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right L hN).trans (widths R j i)
  rw [e.2,show betaAt γ.scheme j = (L:ℝ)*betaAt γ.scheme 0 by
    simpa [L] using (beta_grid (B:=γ.scheme) (l:=l) rfl 0 j).symm,
    Nat.cast_mul,show t/2*((n:ℝ)*L) = t*n*L/2 by ring,mul_comm (L:ℝ)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right rd.2 (Nat.cast_nonneg L)) (exp_pos _).le).trans
      (scaling sz rd.1 hk)

#print axioms Ready.mesh

end Orbit

end YMCS.Level.PureGuard
