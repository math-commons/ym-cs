import CommonPenalty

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

variable (ht : 0 < τ)

variable {J₁ K₁ : ℝ} (N : Lift l M)
namespace Inputs

def Rotates (B : Branch l M β τ A) (N : Lift l M) (η b : ℝ) :=
  ∃ v : Variables l M → (AngleSlot (fine l M) → ℝ),
    Tendsto v (𝓝 0) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 (0:Variables l M), reads N z.1 z.2 (v z) ∧
      ∃ g, lift (atField b (v z)) = rotate g (rawPoint (highField B η b z.1 z.2))

def Turn (B : Branch l M β τ A) (hr : 0 ≤ r) (η δ b : ℝ) :=
  ∃ (L N : Lift l M), accepts hr (δ/2) L ∧ (∀ i, degreePart 1 (L i) = L i) ∧
    accepts hr (1/2) N ∧ (∀ i, Starts 2 (N i)) ∧ Rotates B (L+N) η b

def JetPrice (hr : 0 ≤ r) (K b β : ℝ) (A : Field M → ℝ) :=
  ∃ F : Dens M, pays hr K F ∧ JetOf b β A (SeriesGradient.total F)

def price (l : ℕ+) (r K₁ J₁ : ℝ) := max 1 (loss l r 1*K₁+J₁)

def multiplier (l : ℕ+) (r η D : ℝ) := max 0 (factor l r (-(4*η^2)⁻¹) D)

def combine (N L : Lift l M) (G : Dens (fine l M)) (U : Joint l M) (η : ℝ) :
    TrialCost l M where
  value := reduced (grouped (L+N) G) + U
  linear := L
  angled := N
  η := η

lemma total_cost (f : accepts hr (δ/2) L) (a : accepts hr (1/2) N) (j : δ ≤ 1) :
    accepts hr 1 (L+N) := fun i =>
  (addCost _ _ _).trans ((add_le_add (f i) (a i)).trans (by linarith))

lemma joint_cost (hl : 2 ≤ l.val) (p : 0 ≤ K₁)
    (g : pays hr K₁ G) (q : jointPays (add_nonneg hr hr) J₁ U)
    (a : accepts hr 1 (L+N)) :
    jointPays (add_nonneg hr hr) (price l r K₁ J₁) (combine N L G U η).value :=
  fun i => (addCost _ _ _).trans ((add_le_add (group_price hr G _ hl a p g i) (q i)).trans
    (le_max_right _ _))

theorem actual (p : TrialInput.Represents B η b U)
    (a : accepts hr 1 (L+N)) (w : Rotates B (L+N) η b) :
    Physical B (combine N L G U η).whole.pack L b η (SeriesGradient.total G) := by
  obtain ⟨v,d,n⟩ := w
  refine ⟨v,d,?_⟩
  filter_upwards [d.eventually boxes,n,(continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes] with z hv r hu hx
  refine ⟨r.1,r.2,?_⟩
  rw [TrialCost.whole_eval _ _ _ hu hx,← p _ _ hu hx,← group_read hr z.1 z.2 G _ a hu hx _ hv r.1]
  simp only [combine,SeriesGradient.total,Pi.add_apply,sum_read (box_arg z.1 z.2 hu hx),sum_add_distrib]

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
