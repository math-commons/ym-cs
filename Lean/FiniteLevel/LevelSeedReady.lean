import LevelSeedInside
/-!
# Discharging the analytic hypothesis at the genuine microscopic step
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Seed
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
def At (P : Plan l 1) (h δ ε K : ℝ) (k : ℕ) (β : ℝ) :=
  ∀ {M : Shape} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {G : Dens (fine l M)} {F : Dens M}
    {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)},
    P.Has 0 (fine l M) β C A G → KernelAt P 0 G F B E →
      Source.Check ε K k E (Laws.start _ β k) h δ (Real.sqrt (β/l.val))⁻¹

theorem ready (P : Plan l 1) (hl : 2 ≤ l.val) (he : 0 < ε) :
    ∃ h₀ upper : ℝ, 0 < h₀ ∧ 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ β : ℝ in atTop, At P h δ ε K k β := by
  obtain ⟨s⟩ := choose_scale l P.core.lower P.core.upper
  obtain ⟨b,v⟩ := chart_size s.recipe.pos
  obtain ⟨h₀,p,g⟩ := uniform P hl v.e s.window.e
  obtain ⟨upper,d,get⟩ := Vertex.fixed_cut s 1 he
  refine ⟨h₀,upper,p,d,?_⟩
  intro δ hd hd₁
  obtain ⟨cut,bulk⟩ := get δ hd hd₁
  refine ⟨Vertex.coeff s δ,Vertex.coeff_nn s hd,?_⟩
  intro h a w k n
  filter_upwards [Vertex.start_at (δ:=δ) s he k] with β b₀
  obtain ⟨hb,small⟩ := b₀
  intro M A C G F B E prev core
  have z : 0 < β/l.val := by positivity
  exact first prev core (inv_pos.mpr (Real.sqrt_pos.mpr z)) hd he cut v
    (g h a w prev core) (bulk _) n hb (units z) small

#print axioms ready

end Seed

end YMCS.Level.PureGuard
