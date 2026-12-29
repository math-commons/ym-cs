import CloverShellRotorSource
/-! The same choice supplies zeroth-order bounds and exponential mixing at each integer level, for all test orders. -/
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

theorem source_supply (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (ρ m t : ℝ) (g : 0 < ρ) (u : Sequence l τ g.le m t) (K r : ℝ),
      0 < K ∧ 0 < r ∧ ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ε < 1/10 → Expands u ε ∧
        ∃ q c, 0 < q ∧ 0 < c ∧ q ≤ (u.step 0).next.q/2 ∧ Rates l K ε c ∧
          ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℝ in atTop, SourceAt g u k K r ε q c δ B := by
  obtain ⟨ρ,m,H,t,g,hm,hH,y,j,co,⟨u⟩⟩ := sequence_exists l hl ht
  obtain ⟨s⟩ := choose_scale l (half_pos hm) (add_pos hH (half_pos hm))
  let K := Slice.gain l (m/2) (H+m/2) s.α
  refine ⟨ρ,m,t,g,u,K,s.r/2,gain_pos s.decay _,half_pos s.disk.data.pos,fun k ε ep b =>
    ⟨fun _ d₀ => prefix_control g y j ht hm hH co u d₀ ep (by linarith),?_⟩⟩
  have be : ε < 1/6 := by linarith
  obtain ⟨q,c,h,w,o,z⟩ := first_estimate g y j ht hm hH co u k ep be
  obtain ⟨q₁,h₀,z₁⟩ := layer_mixing g.le y (u.step 0) s τ k ep be
  refine ⟨min q q₁,c,lt_min h h₀,w,(min_le_left _ _).trans o,rates l K c b,fun δ d => ?_⟩
  obtain ⟨r,⟨R⟩,fit⟩ := u.request 0
  filter_upwards [z,z₁,shrink l g (u.step 0) d ep,eventually_gt_atTop 0,
    (size_zero (ε := ε) (by linarith) K).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with B a a₀ i v d₁ M n B₁ E V x₁ x₂ x₃ h₁ h₂ f Z
  have x : 0 < (l.val:ℝ)*B := by positivity
  have kin := working_hessian (.start _ x) ht g y j hm co R fit h₁
  have h₄ := small_mono h₂ (min_le_left _ _)
  have h₃ := small_mono h₄ (o.trans (half_le_self (u.step 0).next.real.le))
  obtain ⟨Y,p⟩ := (kin.matched.2.2.1 V h₃).2
  have price : Controls (m/2) (H+m/2) Z := by rwa [form_unique Z Y]
  refine ⟨⟨⟨a h₁ h₄ Z,by unfold perturbation; positivity,by linarith,?_⟩,
    i x₁ x₂ x₃ h₁ h₃ f,v⟩,half_pos s.disk.data.pos,?_,source_input s v Z price⟩
  · intro inst e
    exact link_uniform s v Z price (by change 2*sizeAt K ε B ≤ 1/2; linarith) e
  · refine a₀ ?_ h₁ kin (small_mono h₂ (min_le_right _ _)) Z
    funext F
    exact mul_div_cancel_left₀ _ x.ne'

end
end YMCS.Torus.Vacuum.Comparison
