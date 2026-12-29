import RadiusNoise

/-!
# A full geometric saving for the noise on every stationary arc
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


lemma scale_noise (l : ℕ+) (q : ℕ) (x : 0 < F)
    (p : 0 < τ) (e : 0 < C) (b : 0 < B)
    (t : 1 ≤ l.val*F/l.val^q) :
    F^4 * (B * (C/(F/τ)) / responseRate l^q) ≤
      B*C*τ*(l.val*F/l.val^q)^4*(1/4:ℝ)^q := by
  have g : F/l.val^q ≤ l.val*F/l.val^q :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left x.le
      (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val)) (by positivity)
  have u : (F/l.val^q)^3 ≤ (l.val*F/l.val^q)^4 :=
    (pow_le_pow_left₀ (by positivity) g 3).trans (pow_le_pow_right₀ t (by decide))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (show 0 ≤ B*C*τ by positivity))
    (show 0 ≤ (1/4:ℝ)^q by positivity))
  rw [responseRate,mul_pow,div_pow,div_pow,one_pow,← pow_mul,← pow_mul,mul_comm q 3]
  field_simp

def NoiseRate (p : Setup l τ k) (C a : ℝ) :=
  ∀ {M N : Shape} {Y : Field (Cells.fine l M) → ℝ} {F : ℝ}
    {T : Field N → Field (Cells.fine l M)} {d : ℕ},
    Arc p Y (l.val*F) T d → a*l.val^d ≤ l.val*F → 0 < F →
    ∀ {n : ℕ} (A : Locations n) (P : Fin n → Label) (i : Fin n),
      Rated p (address N A i)
        (fun U => price F * linkError l M A P (max (F/τ) 0) i (T U))
        (C*(l.val*F/l.val^d)^4*(1/4:ℝ)^d)

theorem ArcDecay.noise (h : Narrow l p.t) (x : ArcDecay p B a) (b : 1 ≤ B) (t : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ NoiseRate p D (max a (max 1 (l.val*τ))) := by
  obtain ⟨C,u,v⟩ := error_rated (p:=p) h
  have g := zero_lt_one.trans_le b
  refine ⟨B*C*τ,by positivity,?_⟩
  intro M N Y F T q path w f n A P i
  rw [max_mul_of_nonneg _ _ (by positivity)] at w
  obtain ⟨y,z⟩ := max_le_iff.mp w
  have a₀ : max 1 (l.val*τ) ≤ l.val*F/l.val^q := (le_div_iff₀ (by positivity)).mpr z
  have a₁ : 1 ≤ F/τ := by
    rw [le_div_iff₀ t,one_mul]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < l.val by positivity)
    exact ((le_max_right _ _).trans a₀).trans (div_le_self (by positivity)
      (one_le_pow₀ (by exact_mod_cast l.pos)))
  rw [max_eq_left (zero_le_one.trans a₁)]
  have paid := x path y A i _ _ (by positivity)
    ((fixed_error l M A P _ i).orbits p) (v _ a₁ M n A P i)
  have r : 0 < responseRate l := by unfold responseRate;positivity
  exact (paid.physical (by positivity) F).relax
    (scale_noise l q f t u g ((le_max_left _ _).trans a₀))

#print axioms scale_noise
#print axioms ArcDecay.noise

end YMCS.Marked.XJ.Match.Compatible
