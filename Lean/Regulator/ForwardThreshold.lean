import ForwardPatch
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)
open YMCS.Ward.Path YMCS.HighForm.Series
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {α δ L ε q a b : ℝ} {Q : Set (Field M)} {P : Window.Sweep l M}

def GaugeInput :=
  ∀ s : ℝ, 0 < s → ∃ (m : ℕ) (d : ℝ), 0 < d ∧
    ∀ M : Shape, Tall m M → SmallFrames s d M

/-- Each accepted rectangle here is the *smaller* saturated graph.
The inverse whitening scale t is universally quantified after r. -/
def UniformForward (l : ℕ+) (δ D L a b s q : ℝ) (m : ℕ) (r : ℝ) :=
  ∀ {M : Shape} {t : ℝ} {Q : Set (Field M)} {P : Window.Sweep l M}
    (chart : Window.Chart Q (δ/t) P), 0 < t → Tall m M →
    (∀ V, Small s V → V ∈ Q) → (∀ V, Small s V → ChartRows P V t q D L) →
      Forward (restrictTo chart.window a b).cut r r

theorem forward_threshold (l : ℕ+) (g : GaugeInput) (x : 0 < δ)
    (d : 0 < D) (z : 0 < L) (u : 0 < a) (v : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ ∀ σ : ℝ, 0 < σ →
      ∃ (s : ℝ) (m : ℕ) (r : ℝ), 0 < s ∧ s ≤ σ ∧ 0 < r ∧
        UniformForward l δ D L a b s q m r := by
  let j := δ/(D*L)
  have e : 0 < j := by unfold j; positivity
  have w : D*(L*j) ≤ δ := by
    rw [← mul_assoc]
    unfold j
    exact (mul_div_cancel₀ _ (by positivity : D*L ≠ 0)).le
  obtain ⟨q,y,h⟩ := chord_exists e
  obtain ⟨p,hp,i⟩ := inscribe u v
  refine ⟨q,y,fun σ α => ?_⟩
  let s := min (min σ p) (q/4)
  have f : 0 < s := by unfold s; positivity
  obtain ⟨m,t₀,t₁,o⟩ := g s f
  obtain ⟨r,pos,free,c⟩ := lower_faces l (by positivity : 0 < q/4) t₁
  refine ⟨s,m,r,f,(min_le_left _ _).trans (min_le_left _ _),pos,?_⟩
  intro M t Q P chart k height domain rows
  have ins : Inscribed a b s :=
    fun h => i (small_mono h ((min_le_left _ _).trans (min_le_right _ _)))
  have rep : SmallFrames s ((coarseLimit l r r)^2/2) M :=
    fun V low => o M height V fun x i j => (low x i j).trans c.le
  exact forward_window chart domain rows ins rep h k z.le e.le w f
    (by linarith only [free,show s ≤ q/4 from min_le_right _ _])

end
end YMCS.Torus.Vacuum.Forest
