import CloverShellTangentUniform
/-! Both the normalized signed estimate and a small link price hold in the same atlas on the same moving stationary sequence. -/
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

def LinkControl (k : ℤ) (B ε c D : ℝ) :=
  Stable W k B ε c ∧ 0 ≤ perturbation ε c B ∧ 16 * sizeAt D ε B ≤ 1 ∧
  ∀ [LinearOrder (Free l M)] (e : Edge l M),
    Entries (balls l M (B^ε)) (fun x => (moved W (√B)⁻¹ x e).val - (U e).val)
      (16 * sizeAt D ε B)

theorem first_links (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (ρ m t : ℝ) (g : 0 < ρ) (u : Sequence l τ g.le m t) (D : ℝ),
      0 < D ∧ ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/6 → Expands u ε ∧
        ∃ q c, 0 < q ∧ 0 < c ∧ q ≤ (u.step 0).next.q/2 ∧
      ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}
        {B₁ E : Branch l M (l.val*B) τ (fun U => (l.val*B) * Torus.energy U)} {V : Field M},
        Continuation.Carries g.le t (u.step 0) (Schur.wilson _) B₁ E → Small q V →
        ∀ Z : Form (Slice.bare l M τ
          (normalizedAction (l.val*B) (fun U => (l.val*B) * Torus.energy U)) V (E.center V)),
          LinkControl Z k B ε c D := by
  obtain ⟨ρ,m,H,t,g,hm,hH,y,j,co,⟨u⟩⟩ := sequence_exists l hl ht
  obtain ⟨s⟩ := choose_scale l (half_pos hm) (add_pos hH (half_pos hm))
  let D := Slice.gain l (m/2) (H+m/2) s.α
  refine ⟨ρ,m,t,g,u,D,gain_pos s.decay _,fun k ε ep b =>
    ⟨fun _ d₀ => prefix_control g y j ht hm hH co u d₀ ep (by linarith),?_⟩⟩
  obtain ⟨q,c,h,w,o,z⟩ := first_estimate g y j ht hm hH co u k ep b
  refine ⟨q,c,h,w,o,?_⟩
  obtain ⟨r,⟨R⟩,fit⟩ := u.request 0
  filter_upwards [z,eventually_gt_atTop 0,(size_zero (ε := ε) (by linarith) D).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with B a v d M B₁ E V h₁ h₂ Z
  have x : 0 < (l.val:ℝ)*B := by positivity
  have kin := working_hessian (.start _ x) ht g y j hm co R fit h₁
  have h₃ := small_mono h₂ (o.trans (half_le_self (u.step 0).next.real.le))
  obtain ⟨Y,p⟩ := (kin.matched.2.2.1 V h₃).2
  refine ⟨a h₁ h₂ Z,by unfold perturbation; positivity,by linarith,?_⟩
  intro inst e
  have price : Controls (m/2) (H+m/2) Z := by rwa [form_unique Z Y]
  exact link_uniform s v Z price (by change 2*sizeAt D ε B ≤ 1/2; linarith) e

end
end YMCS.Torus.Vacuum.Comparison
