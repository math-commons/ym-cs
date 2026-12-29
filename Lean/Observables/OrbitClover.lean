import OrbitDilation

/-!
# The general orbit estimate also controls the ordinary clover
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

open YMCS.Ward
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {X₇ : AbsoluteComposition.Series (AngleSlot M)} {o₇ : ℂ}

open YMCS.Torus.Prediction
open YMCS.AnalyticHistory (tail axis color)
variable {Y₈ : Axis → Links (Cells.fine m M) (AbsoluteComposition.Series (AngleSlot M))}
    {T₈ : Field M → Field (Cells.fine m M)} {g₈ : Field (Cells.fine m M) → ℂ}
    {x₈ : Site (Cells.fine m M)} {X₈ : AbsoluteComposition.Series (AngleSlot (Cells.fine m M))}

variable {q₈ : ℕ}


lemma Fourth.response (e : 4 ≤ l.val) (b₀ : 0 ≤ B) (u : Fourth p B a) :
    ArcDecay p B a := by
  intro M N Y F T q h g n A i f r w y z
  have c := u h g A i f r w y z
  have b : 0 ≤ B*r := mul_nonneg b₀ w
  apply c.relax
  have o : responseRate l ≤ (l.val:ℝ)^4 := by
    rw [responseRate,show (l.val:ℝ)^4 = (l.val:ℝ)^3*l.val from pow_succ _ 3,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast e) (by positivity)
  have m : 0 < responseRate l := by unfold responseRate; positivity
  rw [← pow_mul,mul_comm q 4,pow_mul]
  exact div_le_div_of_nonneg_left b (by positivity) (pow_le_pow_left₀ m.le o q)

lemma raw_clover (e : Narrow l p.t) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (i : Fin n) :
    Rated p (address (Cells.fine l M) A i) (fieldAt (Cells.fine l M) A P i)
      (exp (p.s₂.r * (2*(19*l.val)))*(128*2^8)) := by
  let q : AngleSlot (Cells.fine l M) → Scaled l M := fun e => scaledSite l e.1.1
  obtain ⟨X,b,z,t⟩ := local_fine l M A P i (anglePlace _) q (fun _ _ => rfl)
    (half_pos p.pos).le e
  refine local_rated (by positivity) b ⟨fun u hu => z u hu,?_⟩
  intro u v h
  apply t
  intro j y
  apply h
  apply scaled_restore l
  have c := address_corner l M A i
  rw [dist_comm] at c
  exact (dist_triangle _ _ _).trans ((add_le_add y c).trans_eq (by norm_num))

def rawPrice (p : Setup l τ k) (B : ℝ) :=
  B * (exp (p.s₂.r * (2*(19*l.val)))*(128*2^8))

variable {T₆ : Field N → Field (Cells.fine l M)}

theorem Fourth.mark (e : Narrow l p.t) (b : 0 ≤ B)
    (u : Fourth p B a) (s : Arc p A₁ (l.val*F) T₆ q)
    (z : a*l.val^q ≤ l.val*F) (A : Locations n) (P : Fin n → Label) (i : Fin n) :
    Rated p (address N A i) (fineInput l M A P F i ∘ T₆)
      (rawPrice p B*(l.val*F/l.val^q)^4) := by
  have inv : GaugeFixed (fieldAt (Cells.fine l M) A P i) := by
    intro f U
    exact Y_rotated ..
  have r := u s z A i _ _ (by positivity) (inv.orbits p) (raw_clover e M A P i)
  exact (r.physical (by positivity) (l.val*F)).relax (by
    unfold rawPrice
    rw [div_pow]
    exact le_of_eq (by ring))

#print axioms Fourth.response
#print axioms raw_clover
#print axioms Fourth.mark

end YMCS.Marked.XJ.Match.Compatible
