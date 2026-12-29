import LevelPureLevels
/-!
# A single stationary plan before all cutoff radii, prefix lengths, levels and meshes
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

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}

open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.InfiniteBox

theorem matched_plans :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      Nonempty (Plan l 1) ∧ Matches l := by
  obtain ⟨L₀,disk⟩ := Pure.choose_disk (τ:=1) zero_lt_one
  obtain ⟨L₁,p⟩ := Trial.choose
  obtain ⟨L₂,y⟩ := Canonical.volume_observation (τ:=1) zero_lt_one
  refine ⟨max L₀ (max L₁ L₂),?_⟩
  intro l o hl e
  obtain ⟨v,w⟩ := max_lt_iff.mp e
  obtain ⟨i,j⟩ := max_lt_iff.mp w
  obtain ⟨_,f⟩ := disk l o (by omega) v
  refine ⟨plans (by omega) zero_lt_one f,?_⟩
  intro D θ k G budget
  obtain ⟨V,wV,fam⟩ := y l o hl j k
  obtain ⟨trial,size⟩ := p l o hl i k _ (lt_min zero_lt_one wV)
  refine ⟨V,wV,fam,trial,trial.shared (by omega) size,?_⟩
  intro panels
  have c := panels.thermal G.level G.volume budget
  have pos : 0 < k := by have := G.level; omega
  exact ⟨c.volume (by omega),Trial.gap c pos (by omega) trial⟩

theorem together :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a : ℝ, 0 < a →
        ∃ upper, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
          ∃ p w m e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
            ∃ r, Band P a δ p w m s r ∧
              ∀ (H b : ℕ) (z q d : ℝ), 0 < z → z ≤ 1 → 0 < q → 0 ≤ d →
                Levels P a δ p w s r H b z q d := by
  obtain ⟨L,build⟩ := matched_plans
  refine ⟨L,?_⟩
  intro l o hl e
  obtain ⟨⟨P⟩,both⟩ := build l o hl e
  refine ⟨P,?_⟩
  intro a ha
  obtain ⟨upper,hu,select⟩ := room P (by omega) zero_lt_one ha
  refine ⟨upper,hu,?_⟩
  intro δ i j
  obtain ⟨p,w,core⟩ := select δ i j
  obtain ⟨m,u,v,c⟩ := core.band ha
  refine ⟨p,w,m,u,v,?_⟩
  intro s x y
  obtain ⟨r,f⟩ := c s x y
  exact ⟨r,f,fun H b _ _ _ => f.levels hl both H b⟩

#print axioms matched_plans
#print axioms together

end YMCS.Level.PureGuard
