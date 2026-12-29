import RadiusScheme

/-!
# From local series to the spatial chart norm at the actual mark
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

variable {K : ℝ} {V₅ : Set (View n M)} {C₅ : Field M → Field (Cells.fine l M)}

variable {D₂ : Allowance S₀} {t₀ : ℝ} {h₀ : ℕ}

variable {i₀ j₀ : Fin n} {T₅ : Field N → Field M} {m₀ d₀ : ℕ}

variable {V₆ : Set (View n N)} {C₆ : ℝ}

open YMCS.MeanSeries

variable {g₆ : Field M → ℂ} {x₆ : Site M} {x₇ : Site (Cells.fine l M)}


def anglePlace (M : Shape) : Placement (AngleSlot M) M := fun e i => (e,i)

lemma read_angles (t : ℝ) (u : AngleSlot M → ℝ) :
    linksOf (angles (anglePlace M) (t/2) u) = expPoint t u := rfl

lemma local_rated {X : AbsoluteComposition.Series (AngleSlot M)}
    (b : 0 ≤ d) (z : ‖X‖ ≤ B)
    (h : AbsoluteComposition.Local X (locate ∘ AnalyticHistory.tail) (locate x₆) d
      (fun u => g (expPoint p.t u))) :
    Rated p x₆ g (exp (p.s₂.r * (2*d))*B) := by
  let q : AngleSlot M → _ := locate ∘ AnalyticHistory.tail
  have e (i : AngleSlot M) : cost (RowSubstitution.w q p.s₂.disk.data.pos.le {q i})
      (MeanSeries.letter i 1) ≤ 1 := by
    rw [MeanSeries.letter,atomCost]
    simp [RowSubstitution.w,Finsupp.support_single]
  obtain ⟨u,v,_⟩ := local_row q p.s₂.disk.data.pos.le b z h e
  refine ⟨0,_,u,fun y _ k => ?_⟩
  simp only [sub_zero]
  exact v _ _ k (fun i => by rw [letter_eval,mul_one])

lemma scaled_restore (l : ℕ+) {x y : Site (Cells.fine l M)}
    (h : dist (scaledSite l x) (scaledSite l y) ≤ d) :
    dist (locate x) (locate y) ≤ d * l.val := by
  rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),one_div,inv_mul_eq_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

lemma prediction_rated (e : l.val*(p.t/2) ≤ 1/6656) (i : Fin n)
    (a : LinkPoly (nearLinks (address M A i)) 2 B g) :
    Rated p (address (Cells.fine l M) A i) (g ∘ Vacuum.predict l M)
      (exp (p.s₂.r * (2*(19*l.val)))*B) := by
  let q : AngleSlot (Cells.fine l M) → Scaled l M :=
    fun e => scaledSite l e.1.1
  obtain ⟨X,b,z,t⟩ := local_prediction l (anglePlace _) q (fun _ _ => rfl)
    (half_pos p.pos).le e a
  refine local_rated (by positivity) b ⟨fun u hu => z u hu,?_⟩
  intro u v h
  apply t
  intro j y
  apply h
  apply scaled_restore l
  have c := address_corner l M A i
  rw [dist_comm] at c
  exact (dist_triangle _ _ _).trans ((add_le_add y c).trans_eq (by norm_num))

#print axioms read_angles
#print axioms local_rated
#print axioms scaled_restore
#print axioms prediction_rated

end YMCS.Marked.XJ.Match.Compatible
