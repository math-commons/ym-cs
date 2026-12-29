import LevelReturnPaid
/-!
# The remaining shape condition for signed correlators at thermal volume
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

def StableCaps (g : Grid D θ K₀ l.val) (R : Shape3) (s h σ : ℝ) (d : ℕ) : Prop :=
  ∀ᶠ j in atTop, ∃ J : ℕ → Laws (site g.scheme R j), Thermal.Coherent (fun n => capLaw s (J n)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ X, Checked g R s h σ d (n+j) X ∧ X n = ⟨_,betaAt g.scheme j,J n⟩

theorem StableCaps.stops (hl : 32 ≤ l.val) (pos : 0 < speed g σ)
    (c : StableCaps g R s h σ d) (j : ℕ) :
    Thermal.Stops l 1 K₀ (site g.scheme R j) (betaAt g.scheme j) := by
  refine Thermal.sufficient (x:=fun u => (l.val:ℝ)^u * ((l.val:ℝ)^j*(3*speed g σ))) ?_ ?_
  · have z : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
    exact (tendsto_pow_atTop_atTop_of_one_lt z).atTop_mul_const (by positivity)
  have r₀ : Tendsto (fun n : ℕ => n+j) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  filter_upwards [r₀.eventually c] with n t
  rw [site_grid (B:=g.scheme) (l:=l) rfl,beta_grid (B:=g.scheme) (l:=l) rfl]
  obtain ⟨J,u,b⟩ := t
  refine ⟨_,u,?_⟩
  filter_upwards [b,eventually_gt_atTop 0] with m a w
  obtain ⟨X,h,k⟩ := a
  simpa only [exactLaw,pow_add,mul_assoc] using h.paid hl w k

theorem StableCaps.observations (hl : 32 ≤ l.val) (pos : 0 < speed g σ)
    (c : StableCaps g R s h σ d) : Observations g.scheme l K₀ R :=
  fun j => (c.stops hl pos j).converges

theorem StableCaps.probes (hl : 32 ≤ l.val) (pos : 0 < speed g σ)
    (c : StableCaps g R s h σ d) (j : ℕ)
    {f : Field (site g.scheme R j) → ℂ} (mf : Measurable f)
    {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (exactLaw l g.scheme R K₀ j n).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * observedLimit l 1 K₀ (site g.scheme R j) (betaAt g.scheme j) U
        ∂prior (site g.scheme R j))) :=
  (c.stops hl pos j).probes mf b

#print axioms StableCaps.observations
#print axioms StableCaps.probes

end YMCS.Level.PureGuard
