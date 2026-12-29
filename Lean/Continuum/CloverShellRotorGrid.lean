import CloverShellRotorLocate
/-! All flat outputs have a simultaneous stationary representative with spatial estimates. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

variable {R : Field (fine l M) → ℝ} {E : Branch l M β τ R}
    {w : Allowance} {V₀ : Field M}
variable {g : 0 < ρ} {u : Sequence l τ g.le m t} {q K : ℝ}

def SpatialGrid (u : Sequence l τ g.le m t) (k : ℤ) (K r ε c δ B : ℝ) :=
  ∀ {M : Shape} {n : ℕ}, 0 < n → Tall n M → δ*B ≤ n →
    (∃ B₁ E : Branch l M (l.val*B) τ (wilsonAction l M B),
      Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E) ∧
    ∀ {B₁ E : Branch l M (l.val*B) τ (wilsonAction l M B)},
      Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E →
      (∃ D, WindowStep (u.book 0) (u.step 0).next E D (√B)⁻¹ (widthAt ε B)) ∧
      ∀ D, WindowStep (u.book 0) (u.step 0).next E D (√B)⁻¹ (widthAt ε B) →
        Includes D B ∧ Located D τ B ε k c K r

theorem spatial_grid (hl : 2 ≤ l.val) (ht : 0 < τ) (h : Expands u ε)
    (d : 0 < δ) (p : 0 < q) (w : q ≤ (u.step 0).next.q/2)
    (e : ∀ᶠ B : ℝ in atTop, SourceAt g u k K r ε q c δ B) :
    ∀ᶠ B : ℝ in atTop, SpatialGrid (g := g) u k K r ε c δ B := by
  filter_upwards [e,h δ d 1,Forest.patch_frames g d p] with B a z v M n x y b
  have m := z.1
  have base := u.beginAt (fine l M) (l.val*B) (by positivity)
  refine ⟨Continuation.Available.advance (u.ready 0) ht hl base,?_⟩
  intro B₁ E j
  obtain ⟨i,t₁⟩ := z.2 0 zero_lt_one B le_rfl x y b base j
  refine ⟨i,fun D f => ⟨t₁ D f,locate_source (g := g) (r := r) ht a w ?_ x y b j f⟩⟩
  intro V h₀
  obtain ⟨f₀,s,_⟩ := v M n x y b V h₀ 0
  exact ⟨f₀,s⟩

theorem stationary_mixing (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (ρ m t : ℝ) (g : 0 < ρ) (u : Sequence l τ g.le m t) (K r : ℝ),
      0 < K ∧ 0 < r ∧ ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/10 → Expands u ε ∧
        ∃ c, 0 < c ∧ Rates l K ε c ∧ ∀ δ : ℝ, 0 < δ →
          ∀ᶠ B : ℝ in atTop, SpatialGrid (g := g) u k K r ε c δ B := by
  obtain ⟨ρ,m,t,g,u,K,r,p,o,z⟩ := source_supply hl ht
  refine ⟨ρ,m,t,g,u,K,r,p,o,fun k ε a b => ?_⟩
  obtain ⟨h,q,c,v,f,w,r,e⟩ := z k ε a b
  exact ⟨h,c,f,r,fun δ d => spatial_grid (g := g) hl ht h d v w (e δ d)⟩


end
end YMCS.Torus.Vacuum.Comparison
