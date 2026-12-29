import RadiusLocal

/-!
# Uniform chart bound for the unscaled link-noise component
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


def linkError (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (s : ℝ) (i : Fin n) (U : Field (Cells.fine l M)) :=
  correction s (address M A i) (P i) (Vacuum.predict l M U)

lemma fixed_error (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (s : ℝ) (i : Fin n) : GaugeFixed (linkError l M A P s i) := by
  intro g U
  unfold linkError correction
  rw [averaged_covariant _ _ (Y_continuous 1 _ _) (fun g U => Y_rotated ..) g U,
    Slice.covariance,Y_rotated]

def Narrow (l : ℕ+) (t : ℝ) := l.val*(t/2) ≤ 1/6656

lemma narrow_choice (l : ℕ+) : NearZero (fun _ t => Narrow l t) := by
  refine ⟨1,by norm_num,fun _ _ _ => ⟨(1/6656)/l.val,by positivity,?_⟩⟩
  intro t h w
  unfold Narrow
  have e := (le_div_iff₀ (by positivity)).mp w
  linarith only [e,mul_pos h (show 0 < (l.val:ℝ) by positivity)]

theorem error_rated (h : Narrow l p.t) :
    ∃ C, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ (M : Shape) (n : ℕ) (A : Locations n)
      (P : Fin n → Label) (i : Fin n),
        Rated p (address (Cells.fine l M) A i) (linkError l M A P s i) (C/s) := by
  obtain ⟨C,e,w⟩ := clover_noise
  refine ⟨exp (p.s₂.r*(2*(19*l.val)))*(C*2^8),by positivity,?_⟩
  intro s a M n A P i
  rw [mul_div_assoc]
  exact prediction_rated h i (w s a 2 (by norm_num) M (address M A i) (P i))

lemma Rated.coeff (x : Rated p x₆ g B) (a : ℝ) :
    Rated p x₆ (fun U => (a:ℂ)*g U) (|a| * B) := by
  obtain ⟨z,X,b,t⟩ := x
  refine ⟨(a:ℂ)*z,a • X,?_,fun v hv u => ?_⟩
  · rw [scaleCost]; exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  change Evaluation.test _ _ = _
  rw [map_smul]
  change a • Evaluation.evaluate _ X = _
  rw [t v hv u,Complex.real_smul,mul_sub]

lemma Rated.minus (x : Rated p x₆ g B) (y : Rated p x₆ g₆ C) :
    Rated p x₆ (fun U => g U - g₆ U) (B+C) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,abs_neg,abs_one,
    one_mul,sub_eq_add_neg] using x.add (y.coeff (-1))

lemma Rated.physical (x : Rated p x₆ g B) (a : 0 ≤ B) (F : ℝ) :
    Rated p x₆ (fun U => price F*g U) (F^4*B) := by
  have t : price F = ((4*(F/4)^4:ℝ):ℂ) := by unfold price;push_cast;rfl
  rw [t]
  apply (x.coeff _).relax
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ F^4 by positivity]) a

#print axioms fixed_error
#print axioms narrow_choice
#print axioms error_rated
#print axioms Rated.coeff
#print axioms Rated.minus
#print axioms Rated.physical

end YMCS.Marked.XJ.Match.Compatible
