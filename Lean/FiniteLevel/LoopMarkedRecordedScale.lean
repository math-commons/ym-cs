import LoopMarkedRecorded

/-!
# Canonical price and full outgoing rate on a retained schedule
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Torus.Vacuum YMCS.Triple
open Cells Slice Slice.Continuation Comparison
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Conversion Combined Combined.Axial Comparison.Window
open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.MeanSeries
open Forest (Profile LawIndex component)
open Retained Forest.Repeated
open YMCS.SpectralRows YMCS.HighForm.Series
variable {l : ℕ+} {M N : Shape} {β τ t b c ε δ : ℝ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {C : Schur.Cov (fine l M)}
    {m H R K : ℝ} {s₀ s : Scale l m H} {W₀ : Comparison.Window l M}
    {Λ θ γ : ℝ} {g : 0 < γ}
    {D₁ D₂ D D₀ δ₁ J₀ ρ₁ μ : ℝ} {G₀ : Frame.Chart}
    {z₀ : ℕ → Level} {book : Ledger z₀}
    {k : ℤ} {L₀ T₀ D₃ γ₁ β₀ : ℝ} {n i : ℕ}
    {G : Dens (fine l M)} {F : Dens M} {E : Branch l M β τ (candidate i t β A G)}
    {I J : Laws (fine l M)} {T₁ : Profile (fine l M)} {hs : 0 ≤ heat τ ε}

variable (pre : PrefixBounds s₀ s τ t b c R K δ γ₁ D₃ T₀ k n z₀)
    (bal : book.Balanced s t L₀ T₀ n) (hi : i+1 ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₀ s R K t c τ (fun _ => δ) N β₀ k i
      ⟨fine l M,β,C,A,G⟩ I J T₁)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (mv : Move s₀ s R K t c ε δ B E W₀)
    (tag : Recorded t c b k book (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (J.out W₀.cut hs))
    (ret : Retains s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ n z₀)
    (ht : 0 < τ) (cv : Convertible t)
    {ρ σ : ℝ} (hp : 0 < ρ) (small : ρ * rootRate l γ Λ θ ≤ 1)
    (hσ : 0 ≤ σ) (rt : 2*σ ≤ γ)


def uniformRadius (l : ℕ+) (γ Λ θ : ℝ) := (max 1 (rootRate l γ Λ θ))⁻¹

lemma uniform_ok (l : ℕ+) (γ Λ θ : ℝ) :
    0 < uniformRadius l γ Λ θ ∧ uniformRadius l γ Λ θ * rootRate l γ Λ θ ≤ 1 := by
  have h := zero_lt_one.trans_le (le_max_left (1:ℝ) (rootRate l γ Λ θ))
  exact ⟨inv_pos.mpr h,(inv_mul_le_iff₀ h).mpr (by simp)⟩

lemma full_rate (r₀ : s.r ≤ γ * (1/l.val)) : 2 * rateOut s ≤ γ := by
  rw [rateOut]
  have y := mul_le_mul_of_nonneg_right r₀ (by positivity : (0:ℝ) ≤ l.val)
  rw [mul_assoc,one_div,inv_mul_cancel₀ (by positivity : (l.val:ℝ) ≠ 0),mul_one] at y
  linarith

lemma Retains.of_prefix
    {U W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (cp : ∀ j < n, Coupled s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ
      (z₀ j) (z₀ (j+1)) (U j) (W j)) :
    Retains s₀ s G₀ τ g D K R D₀ δ₁ J₀ ρ₁ t μ Λ D₁ D₂ θ n z₀ :=
  fun _ h => ⟨_,_,cp _ h⟩

include pre bal hi plan he sq mv tag ret ht cv in
theorem signed_uniform (r₀ : s₀.r ≤ γ * (1/l.val)) :
    ExactSource s E t c ε δ J.a ∧
    ∃ L : JointLift l M,
      Original s E t c (uniformRadius l γ Λ θ) (rate_pos s).le L := by
  obtain ⟨a,d⟩ := uniform_ok l γ Λ θ
  exact signed_original pre bal hi plan he sq mv tag ret ht cv a d (rate_pos s).le
    (full_rate (pre.same.le.trans r₀))

#print axioms uniform_ok
#print axioms full_rate
#print axioms Retains.of_prefix
#print axioms signed_uniform
end YMCS.Torus.WilsonLoop.Marked.Ball
