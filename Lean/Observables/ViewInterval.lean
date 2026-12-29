import ViewCenter

/-!
# A purely stationary interval test, with one power of slack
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

variable {H₅ : ℝ} {f₅ : Fin n → Field (Cells.fine l M) → ℂ}

/-- Gauge-invariant input and output functions enter only through their
difference along a stationary map. No kernels or signed measures occur. -/
def DecayAlong (p : Setup l τ k) (q : Fin n → Site M)
    (C : Field M → Field (Cells.fine l M)) (V : Set (View n M)) (j : ℕ) (B : ℝ) :=
  ∀ i : Fin n, ∀ (f : Field (Cells.fine l M) → ℂ) (g : Field M → ℂ),
    GaugeFixed f → GaugeFixed g → ∀ r : ℝ, 0 ≤ r →
    Rated p (q i) (fun U => g U - f (C U)) r →
    ∀ v ∈ V, v.height ≤ j ∧ Rated p (v.sites i)
      (fun U => g (v.pull U) - f (C (v.pull U)))
      (B * r / responseRate l ^ (j - v.height))

lemma response_price (l : ℕ+) (e : 2 ≤ l.val) :
    responseRate l ≤ growth l := by
  have a : (2:ℝ) ≤ l.val := by exact_mod_cast e
  unfold responseRate growth
  nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (l.val:ℝ)^3 by positivity)]

lemma interval_price (e : 2 ≤ l.val) (a : 0 < K) (y : ∀ i, 0 < w i)
    (b : 1 ≤ B) {m : ℕ} (h : m ≤ j) (i : Fin n) :
    B * tagRates (share K B j) (responseRate l) w j i / responseRate l ^ (j-m) ≤
      tagRates (incrementAt K j) (growth l) w m i := by
  have p : 0 < responseRate l := by unfold responseRate; positivity
  have q : 0 < B := zero_lt_one.trans_le b
  have v : 0 ≤ incrementAt K j := by unfold incrementAt; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (response_price l e) m) v) (y i).le)
  unfold tagRates share
  rw [div_eq_iff (pow_pos p _).ne']
  rw [show responseRate l ^ j = responseRate l ^ (j-m) * responseRate l ^ m from
    by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp

theorem DecayAlong.full (d : DecayAlong p q₅ C₅ V₅ j B)
    (e : 2 ≤ l.val) (a : 0 < K) (y : ∀ i, 0 < w i) (b : 1 ≤ B)
    (r : regularMarks φ) (s : regularMarks ψ)
    (x : AtEach p q₅ (diffLift ψ φ C₅) (tagRates (share K B j) (responseRate l) w j)) :
    Budgeted p (growth l) w V₅ (diffLift ψ φ C₅) (incrementAt K j) := by
  intro v hv i
  have z : 0 ≤ tagRates (share K B j) (responseRate l) w j i :=
    mul_nonneg (mul_nonneg (share_nonneg a b _)
      (pow_nonneg (by unfold responseRate; positivity) _)) (y i).le
  obtain ⟨k,h⟩ := d i (φ i) (ψ i) (r i).2 (s i).2 _ z (x i) v hv
  exact h.relax (interval_price e a y b k i)

lemma advance (e : 2 ≤ l.val) (a : 0 < K) (y : ∀ i, 0 < w i) (b : 1 ≤ B)
    (d : DecayAlong p q₅ C₅ V₅ j B)
    (r : InBudget p K w (j+1) (before V₅ C₅ q₄ j) φ)
    (s : Incoming ψ (scaleCap K l w j))
    (x : AtEach p q₅ (diffLift ψ φ C₅) (tagRates (share K B j) (responseRate l) w j)) :
    InBudget p K w j V₅ ψ := by
  have u := r.analytic.earlier.add (d.full e a y b r.incoming.regular s.regular x)
  have id : (fun i U => (φ i ∘ C₅) U + diffLift ψ φ C₅ i U) = ψ := by
    funext i U
    simp [diffLift]
  rw [id,consume] at u
  exact ⟨s,u⟩

#print axioms response_price
#print axioms interval_price
#print axioms DecayAlong.full
#print axioms advance

end YMCS.Marked.XJ.Match.Compatible
