import DepthQuartic
import DeckSpectrum

/-! Same-coupling branches agree as germs. A route at the same final
coupling transfers the absolute tail estimate to every actual stage. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation
open Germ YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition
open YMCS.Evaluation YMCS.MeanSeries YMCS.Degrees YMCS.SeriesGradient
open YMCS.SpatialCost YMCS.ClassicalTail YMCS.RowSubstitution

lemma stage_branch {A F : Field (fine l M) → ℝ} {β γ : ℝ}
    {Q : Schur.Cov (fine l M)} (s : Solved τ (fine l M) β Q A) (ht : 0 < τ)
    (b : Branch l M β τ A) (c : Branch l M γ τ F)
    (a : β = γ) (e : A =ᶠ[𝓝 1] F) : b.output =ᶠ[𝓝 1] c.output := by
  subst γ
  refine EventuallyEq.trans ?_ (same_price c e)
  filter_upwards [Combined.Axial.branch_same s ht b (rebase c e)] with x u
  simp only [Branch.output,u]

lemma HistoryAt.same (ht : 0 < τ) (x y : HistoryAt l τ M) (g : x.n = y.n)
    (e : x.β = y.β) : x.F =ᶠ[𝓝 1] y.F := by
  suffices h : ∀ n, ∀ {N : Shape} (a b : HistoryAt l τ N), a.n = n → b.n = n →
      a.β = b.β → a.F =ᶠ[𝓝 1] b.F from h _ x y g rfl e
  intro n
  induction n with
  | zero =>
    rintro N ⟨i,β,C,A,u⟩ ⟨j,γ,D,F,v⟩ (rfl : i = 0) (rfl : j = 0) (w : β = γ)
    subst γ
    cases u
    cases v
    exact .rfl
  | succ n ih =>
    intro N a b d f q
    obtain ⟨a,rfl⟩ := a.peel (by omega)
    obtain ⟨b,rfl⟩ := b.peel (by omega)
    have z : a.old.β = b.old.β := (div_left_inj' (by positivity : (l.val:ℝ) ≠ 0)).mp q
    exact stage_branch (Inputs.solved a.old.live) ht a.B b.B z
      (ih a.old b.old (Nat.succ.inj d) (Nat.succ.inj f) z)

def Prices (l : ℕ+) (τ t H : ℝ) :=
  ∀ {N : Shape} (x : HistoryAt l τ N), ∃ G : Dens N, Describes t x.β x.F G ∧
    ∀ j, ‖tail G j‖ ≤ H

theorem prices (ht : 0 < τ) (h : Criterion.UniformDisk l τ) :
    ∃ t H : ℝ, 0 < t ∧ 0 ≤ H ∧ Prices l τ t H := by
  obtain ⟨α,D,J,δ,p,_,_,_,_,f⟩ := h
  obtain ⟨_,_,R,D₀,σ,b,_,_,_,hb,_,k⟩ := f α p le_rfl
  obtain ⟨K,n,hk,_,r⟩ := k α p le_rfl 0 le_rfl (fun _ => 0) tendsto_const_nhds
  obtain ⟨ρ,_,_,z⟩ := r.exists
  obtain ⟨u,i,_,_,_,v⟩ := z b hb le_rfl
  have a : 0 < ρ := u.trans_le i
  refine ⟨_,K*ρ^3,u,by positivity,?_⟩
  intro N x
  obtain ⟨C,F,G,bg⟩ := v x.n N x.β (Schur.history (tower_properties (data (Inputs.solved x.live)).2.1).1).1
  let y : HistoryAt l τ N := ⟨_,_,_,_,Inputs.reached p p bg⟩
  have same : x.F =ᶠ[𝓝 1] F := x.same ht y rfl rfl
  obtain ⟨_,d,b₀⟩ := Route.ends p p bg
  refine ⟨G,?_,fun j => (boundNorm _ _).trans (b₀ j)⟩
  filter_upwards [d,(lifting.comp (small_field (M := N) ((ρ*σ)*b))).eventually same] with w e g
  change x.F (lift (atField ((ρ*σ)*b) w)) = F (lift (atField ((ρ*σ)*b) w)) at g
  simp only [normalized,normalizedAction,g] at e ⊢
  exact e

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
