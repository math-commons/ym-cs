import LiftUpdate

/-!
# Prices for fields modulo constants on the recorded chart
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

variable {z z₁ : Fin n → ℂ} {T₀ T₁ : ℝ} {ψ₁ : Fin n → Field M → ℂ}

def Rated (p : Setup l τ k) (x : Site M) (f : Field M → ℂ) (a : ℝ) :=
  ∃ (z : ℂ) (X : AbsoluteComposition.Series (AngleSlot M)),
    SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) X ≤ a ∧
    FieldSeries p.t p.c (fun V => f V - z) X

variable {y : Site M} {f₀ g₀ : Field M → ℂ}

lemma Rated.add (h : Rated p y f₀ T₀) (k : Rated p y g₀ T₁) :
    Rated p y (fun V => f₀ V + g₀ V) (T₀+T₁) := by
  obtain ⟨z,X,a,x⟩ := h
  obtain ⟨w,Y,b,y⟩ := k
  refine ⟨z+w,X+Y,(addCost _ _ _).trans (add_le_add a b),?_⟩
  intro u e t
  rw [map_add,x u e t,y u e t]
  ring

lemma Rated.relax (h : Rated p y f₀ T₀) (c : T₀ ≤ T₁) : Rated p y f₀ T₁ := by
  obtain ⟨z,X,a,x⟩ := h
  exact ⟨z,X,a.trans c,x⟩

lemma Rated.shift (h : Rated p y f₀ T₀) (z : ℂ) : Rated p y (fun V => f₀ V - z) T₀ := by
  obtain ⟨w,X,a,x⟩ := h
  refine ⟨w-z,X,a,fun u e t => ?_⟩
  rw [x u e t]
  ring

lemma Rated.normalize (h : Rated p y f₀ T₀) (b : 0 < T₁) :
    ∃ (z : ℂ) (X : AbsoluteComposition.Series (AngleSlot M)),
    SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le y) X ≤ T₀/T₁ ∧
    FieldSeries p.t p.c (fun V => (f₀ V - z) / (T₁:ℂ)) X := by
  obtain ⟨z,X,a,x⟩ := h
  refine ⟨z,T₁⁻¹ • X,?_,?_⟩
  · rw [scaleCost,abs_of_pos (inv_pos.mpr b),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right a b.le
  intro u h t
  change Evaluation.test _ _ = _
  rw [map_smul]
  change T₁⁻¹ • evaluate _ X = _
  rw [x u h t,Complex.real_smul,Complex.ofReal_inv,inv_mul_eq_div]

lemma chart_small (p : Setup l τ k) : p.c < 1 :=
  p.room.strict.trans (p.room.stays.trans_lt (p.ad.trans p.hd))

lemma Rated.point (h : Rated p y f₀ T₀) :
    ∃ z : ℂ, ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ p.c → ‖f₀ (expPoint p.t u) - z‖ ≤ T₀ := by
  obtain ⟨z,X,a,x⟩ := h
  refine ⟨z,fun u e => ?_⟩
  have k := unit_box (e.trans (chart_small p).le)
  exact (congrArg norm (x u e k).symm).trans_le
    ((Evaluation.contract _ _).trans ((boundNorm _ _).trans a))

#print axioms Rated.add
#print axioms Rated.relax
#print axioms Rated.shift
#print axioms Rated.normalize
#print axioms chart_small
#print axioms Rated.point

end YMCS.Marked.XJ.Match.Compatible
