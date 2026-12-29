import SelectedInputs

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

open Smoothing.MatrixData
namespace Criterion

open VacuumDensity Inputs

def SelectedDisk (l : ℕ+) (τ L₀ : ℝ) :=
  ∃ α D J δ, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < δ ∧ δ ≤ 1/4 ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∃ R D₀ σ b₀, 1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < σ ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧
    ∀ a, ∀ ha : 0 < a, a ≤ r →
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ ∧
      ∀ b, 0 < b → b ≤ b₀ →
      let t := (ρ*σ)*b
      0 < t ∧ t ≤ ρ ∧ Disk t J ∧ ResponseAt l τ h D K R D₀ δ ρ t ∧
      TransitionAt l τ h ha D K R D₀ δ J ρ t ∧
      Runs l τ h ha D K R D₀ δ J ρ t ∧ Selected l τ h D R D₀ δ b a L₀

theorem selected_disk {L₀ : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (face : FaceTest l τ μ L₀) (link : c ≤ L₀*YMCS.Ward.Path.ratio l)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : SelectedDisk l τ L₀ := by
  obtain ⟨α,D,J,b₀,h₁,h₂,h₃,h₄,h₅,w⟩ := common_inputs l hl ht
  obtain ⟨γ,K₁,i₁,i₂,jet⟩ := all_jets l ht cubic quartic
  obtain ⟨η,δ,θ,j₁,j₂,j₃,j₄,j₅,j₆,g⟩ := room k
  refine ⟨min α (min γ (min (μ/2) θ)),D,J,δ,by positivity,h₂,h₃,j₃,j₄,?_⟩
  intro r h a
  obtain ⟨z,y⟩ := le_min_iff.mp a
  obtain ⟨v,y⟩ := le_min_iff.mp y
  obtain ⟨u,e⟩ := le_min_iff.mp y
  obtain ⟨r₁,r₂,J₁,_,supply,f⟩ := w r h z
  obtain ⟨σ,t₁,t₂⟩ := f η δ K₁ j₁ j₂ j₃ j₄ (g r e) i₂
  have rot := all_turns h.le k.1 j₁.le j₅ (cut (by linarith : r+r ≤ μ) s)
  have more := Smoothing.prepare (Smoothing.MatrixData.budget_pos l (r+r) k.1 j₁.le)
  obtain ⟨d,o,m⟩ := Metric.mem_nhdsWithin_iff.mp (rot.and more)
  refine ⟨r₁,r₂,Inputs.price l r K₁ J₁,multiplier l r η D,σ,min b₀ (d/2),
    le_max_left _ _,le_max_left _ _,t₁,by positivity,(min_le_left _ _).trans h₅,?_⟩
  intro a ha low
  obtain ⟨K,_,p₁,_,p₃⟩ := t₂ a ha low 0 le_rfl (fun _ => 0) tendsto_const_nhds
  refine ⟨K,p₁,?_⟩
  filter_upwards [p₃] with ρ q
  refine ⟨q.1,?_⟩
  intro b hb r₃
  obtain ⟨b₁,b₂⟩ := le_min_iff.mp r₃
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := q.2.2 b hb b₁
  have f : Jets l τ h.le K₁ b := jet r h.le v b hb (b₁.trans h₅)
  obtain ⟨x,y⟩ := m (a := b) ⟨by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb]
    linarith,hb⟩
  have tiny : r+r ≤ μ := by linarith
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆ f x,select_inputs h ht hl hb j₁ j₂ j₃ (by linarith) (g r e)
    i₂ low k.1 j₅ link (cut tiny s) (face_cut tiny face) y (supply b hb b₁) f⟩

end Criterion
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
