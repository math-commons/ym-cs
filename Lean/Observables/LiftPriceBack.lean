import LiftIncoming

/-!
# Spatial price of returning to the parent site
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

open YMCS.Torus.Vacuum.Slice (Form Modes)
open YMCS.Torus.Vacuum.Slice.Continuation
open Forest.Repeated
variable {ε : ℝ} {Y₁ : Field (Cells.fine l M)} {D₃ : Field (Cells.fine l M) → ℝ}
    {T₃ : Form (Slice.bare l M τ D₃ Y₀ Y₁)} {U₁ : Comparison.Window l M}

variable {A₁ P₁ : Field (Cells.fine l M) → ℝ}
    {B₁ : Branch l M β τ A₁} {E₁ : Branch l M β τ P₁} {hε : 0 ≤ heat τ ε}
    {u₁ : Slice.AngleSlot M → ℝ}

variable {ι 𝒜 : Type} [Fintype ι] [LinearOrder ι] [Countable 𝒜]
    {V₀ : Vertices.Input ι 𝒜 Colour.Triple ℂ}
    {P₀ : Vertices.Parameters} {tag : 𝒜 → Option (Fin n)} {v₀ : 𝒜 → ℂ}
    {c₁ : Fin n → ℂ} {e₀ : Slice.Free l M ↪ ι}

open YMCS.Marked.Rows
open YMCS.Torus.Vacuum.Slice (Free Scaled anchor)
variable {Λ' Δ : Type} [Countable Λ'] [Countable Δ]
    {V' : Vertices.Input (Free l M) Λ' Colour.Triple ℂ}
    {v' : Λ' → ℂ} {D' : Λ' → ℝ}
    {W' : Vertices.Input (Free l M) Δ Colour.Triple ℂ}
    {a' : Δ → Fin n} {w' : Δ → ℂ} {d' : Δ → ℝ}
    {q' : Fin n → Scaled l M}


open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open YMCS.Torus.Vacuum.Slice
open YMCS.HighForm.Series

open YMCS.Torus.Vacuum.Slice (AngleSlot)
open YMCS.Torus.Vacuum.Slice.BoundMarks (correction)
variable {D₄ : Fin n → AbsoluteSeries.A (TwoFields.Key l M (AngleSlot M))}
  {q₄ : Fin n → Site (Cells.fine l M)} {G₄ : TwoFields.Source l M (AngleSlot M)} {ξ₄ : ℝ}

variable {q₅ : Fin n → Site M} {w₁ : Fin n → ℝ}
variable {L₅ : TwoFields.LiftRows l M (AngleSlot M)}

open Metric

lemma home_price (l : ℕ+) (x : Site (Cells.fine l M)) :
    dist (scaledSite l x) (scaledSite l (start l (parent l M x))) ≤ 3 := by
  rw [dist_comm,scaledSite,scaledSite,Ward.Path.scaled (by positivity),one_div]
  have e := distance_corner l x
  rw [Ward.Path.corner,Ward.Path.scaled (Ward.Path.ratio_pos _).le] at e
  exact e

lemma home_diameter (l : ℕ+) (x : Site (Cells.fine l M)) (U : Finset (AngleSlot M)) :
    diam ({locate (parent l M x)} ∪ (locate ∘ AnalyticHistory.tail) '' (U : Set (AngleSlot M))) ≤
    3 + diam ({scaledSite l x} ∪ TwoFields.whereAt (TwoFields.corners l M) ''
      (U : Set (AngleSlot M))) := by
  let f := TwoFields.whereAt (TwoFields.corners l M)
  let A := {scaledSite l x} ∪ f '' (U : Set (AngleSlot M))
  have one (a) (ha : a ∈ U) :
      dist (locate (parent l M x)) (locate (AnalyticHistory.tail a)) ≤ 3 + diam A := by
    rw [← corner_distance l]
    exact (dist_triangle _ (scaledSite l x) _).trans
      (add_le_add ((dist_comm ..).trans_le (home_price l x))
        (dist_le_diam_of_mem (Set.toFinite A).isBounded (Or.inl rfl) (Or.inr ⟨a,ha,rfl⟩)))
  apply diam_le_of_forall_dist_le (add_nonneg (by norm_num) diam_nonneg)
  rintro y (rfl | ⟨a,ha,rfl⟩) z (rfl | ⟨b,hb,rfl⟩)
  · rw [dist_self]
    exact add_nonneg (by norm_num) diam_nonneg
  · exact one b hb
  · rw [dist_comm]
    exact one a ha
  simp only [Function.comp_apply]
  rw [← corner_distance l]
  exact (dist_le_diam_of_mem (Set.toFinite A).isBounded (Or.inr ⟨a,ha,rfl⟩)
    (Or.inr ⟨b,hb,rfl⟩)).trans (le_add_of_nonneg_left (by norm_num))

lemma home_bound {m H : ℝ} (s : Scale l m H) (e : 2 ≤ l.val)
    (x : Site (Cells.fine l M)) (X : AbsoluteComposition.Series (AngleSlot M)) :
    cost (siteCost s.r s.disk.data.pos.le (parent l M x)) X ≤ exp (3*s.r) *
      cost (BoundMarks.outgoing s (TwoFields.corners l M) x) X := by
  have r : s.r ≤ rateOut s := by
    have a : (2:ℝ) ≤ l.val := by exact_mod_cast e
    rw [rateOut]
    nlinarith [s.disk.data.pos]
  have t := SpatialCost.converges (BoundMarks.outgoing s (TwoFields.corners l M) x) X
  unfold SpatialCost.cost
  rw [← tsum_mul_left]
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (t.mul_left _)
  intro j
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [siteCost,BoundMarks.outgoing,RowSubstitution.w,← exp_add,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (home_diameter l x j.support) s.disk.data.pos.le).trans ?_
  rw [mul_add,mul_comm s.r 3]
  exact add_le_add_right (mul_le_mul_of_nonneg_right r diam_nonneg) _

#print axioms home_price
#print axioms home_diameter
#print axioms home_bound

end YMCS.Marked.XJ.Match.Compatible
