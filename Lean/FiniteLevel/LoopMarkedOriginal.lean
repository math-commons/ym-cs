import LoopMarkedConvertedRead

/-!
# Existence of one common marked series lift for the unrotated shock field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)
variable {T₀ : Fields M} (cvt : ConversionAt Angular.test (t/2) T₀)
    (u₀ : ImplicitRows.Rows (rawMark l M) (rawMark l M) hγ 1 (front T₀))


structure Original (s : Scale l m H) (E : Branch l M β τ A) (t b ρ : ℝ)
    (hσ : 0 ≤ σ) (L : JointLift l M) : Prop where
  room : b < 1
  radius : 0 < ρ
  rows : UnitRows (TwoFields.corners l M) hσ (locate ∘ AnalyticHistory.tail) L
  real : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → ∀ B : CoreForm E t v,
    ∀ ε : ℝ, ∀ X : Modes l M,
      (∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) →
      rowAt L (highArgument (scaleHigh s) ε X) (rc v) = rc (kickPoint B s ρ ε X)

include disk₀ hp room a cvt u₀ in
theorem Original.make (s : Scale l m H) :
    Original s E t b ρ hσ (converted T₀ V ρ) :=
  ⟨disk₀.room,hp,converted_unit hσ disk₀ hp room a u₀,
    fun _ hv₀ B₀ _ X v₀ => converted_readback disk₀ hv₀ B₀ cvt u₀ s X v₀⟩

include disk₀ hp room a in
theorem Original.ofDisk (s : Scale l m H) (w : Convertible t) :
    ∃ L : JointLift l M, Original s E t b ρ hσ L := by
  obtain ⟨T₁,g,k⟩ := w.fronts l M hγ
  exact ⟨_,Original.make hσ disk₀ hp room a g k s⟩

include mv in
theorem original_rows (w : Convertible t) :
    ∃ γ L₀ : ℝ, 0 ≤ γ ∧ 0 ≤ L₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ * L₀ ≤ 1 →
      ∀ σ : ℝ, ∀ hσ : 0 ≤ σ, 2*σ ≤ γ →
      ∃ L : JointLift l M, Original s E t b ρ hσ L := by
  obtain ⟨r,k,hr,V₀,g⟩ := root_disk mv
  exact ⟨r,k,hr,g.nonnegative,fun _ a₁ a₂ _ h₁ h₂ =>
    Original.ofDisk h₁ g a₁ a₂ h₂ s w⟩

include mv in
theorem zero_rate_original (w : Convertible t) :
    ∃ ρ : ℝ, ∃ L : JointLift l M, Original s E t b ρ le_rfl L := by
  obtain ⟨g,k,z,h,y⟩ := original_rows mv w
  have u : 0 < k + 1 := by positivity
  exact ⟨_, y (k+1)⁻¹ (inv_pos.mpr u)
    (by rw [inv_mul_le_iff₀ u]; linarith) 0 le_rfl (by simpa using z)⟩

#print axioms Original.make
#print axioms Original.ofDisk
#print axioms original_rows
#print axioms zero_rate_original
end YMCS.Torus.WilsonLoop.Marked.Ball
