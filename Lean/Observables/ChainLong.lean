import ChainCurl

/-!
# Only the asymptotic link and curl bounds need to be supplied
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

variable {T₆ : Field N → Field (Cells.fine l M)}

variable {V₇ W₇ U₇ : Field M} {C₇ : Field N → Field M}
    {D₇ : AngleSlot M → AbsoluteComposition.Series (AngleSlot N)}
    {D₈ : AngleSlot (Cells.fine l M) → AbsoluteComposition.Series (AngleSlot M)}

variable {b₈ : Site N → Site M}


def LateLinks (p : Setup l τ k) (C a : ℝ) :=
  ∀ᶠ d : ℕ in atTop, ∀ {M : Shape} {Y : Field (Cells.fine (dilation l d) M) → ℝ}
    {β : ℝ} {T : Field M → Field (Cells.fine (dilation l d) M)},
    Arc p Y β T d → a*l.val^d ≤ β → ∃ X,
      ReadsArc p T X ∧
      (∀ i x j, SpatialCost.cost
        (RowSubstitution.w (markCorner (dilation l d) M) p.s₂.disk.data.pos.le
          {inUnits l d x}) (X i x j) ≤ C*unitScale l d) ∧
      (∀ i x j k, SpatialCost.cost
        (RowSubstitution.w (markCorner (dilation l d) M) p.s₂.disk.data.pos.le
          {inUnits l d x}) (curl (X i) x j k) ≤ C*unitScale l d*unitScale l d)

lemma PotentialBound.raise (x : PotentialBound p m M C Y₈) (e : C ≤ B) :
    PotentialBound p m M B Y₈ := by
  have h := Ward.Path.ratio_pos m
  exact ⟨fun a y i => (x.angle a y i).trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right e h.le)), fun a y i j => (x.face a y i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e h.le) h.le)⟩

lemma UnitBound.finite (x : UnitBound p m M Y₈) :
    PotentialBound p m M (curlPrice p * (m.val:ℝ)^2) Y₈ := by
  have z : 0 < (m.val:ℝ) := by positivity
  have u : (1:ℝ) ≤ m.val := by exact_mod_cast m.pos
  have h : 1 ≤ curlPrice p := by unfold curlPrice;linarith [exp_pos p.s₂.r]
  constructor
  · intro i y j
    refine le_min (x i y j) ((x i y j).trans ?_)
    rw [Ward.Path.ratio,pow_two,mul_assoc,mul_assoc,mul_inv_cancel₀ z.ne',mul_one]
    exact one_le_mul_of_one_le_of_one_le h u
  intro i y j k
  refine (x.curl_price i y j k).trans_eq ?_
  unfold Ward.Path.ratio
  field_simp

lemma units_eq (l : ℕ+) (j : ℕ) : unitScale l j = ((l.val:ℝ)^j)⁻¹ := by
  rw [unitScale,Ward.Path.ratio,show (dilation l j).val = l.val^j from rfl,Nat.cast_pow]

theorem LateLinks.all (hl : 1 < l.val) (u : LateLinks p C a) :
    ∃ B, 0 ≤ B ∧ LinkBounds p B a := by
  have z : Tendsto (fun j : ℕ => (l.val:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl)
  obtain ⟨k,h⟩ := eventually_atTop.mp (u.and (z.eventually (eventually_ge_atTop C)))
  have t : 0 ≤ curlPrice p := by unfold curlPrice;positivity
  refine ⟨max C (curlPrice p * (l.val^k:ℝ)^2),le_max_of_le_right (by positivity),?_⟩
  intro d _ M Y β T path g
  by_cases e : k ≤ d
  · obtain ⟨v₀,w⟩ := h d e
    obtain ⟨X,b,y,f⟩ := v₀ path g
    have m : C*unitScale l d ≤ 1 := by
      rw [units_eq,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
      exact w
    have q : PotentialBound p (dilation l d) M C X :=
      ⟨fun i x j => le_min ((y i x j).trans m) (y i x j),f⟩
    exact ⟨X,q.raise (le_max_left _ _),b⟩
  obtain ⟨X,v,w⟩ := path.analytic
  refine ⟨X,(UnitBound.finite v).raise (le_max_of_le_right ?_),w⟩
  rw [show (dilation l d).val = l.val^d from rfl,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val) (by omega)) _) t

#print axioms PotentialBound.raise
#print axioms UnitBound.finite
#print axioms units_eq
#print axioms LateLinks.all

end YMCS.Marked.XJ.Match.Compatible
