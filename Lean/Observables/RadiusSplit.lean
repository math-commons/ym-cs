import RadiusApply

/-!
# Isolate the deterministic clover comparison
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


def directCoarse (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label) (F : ℝ)
    (i : Fin n) (U : Field (Cells.fine l M)) :=
  price F * fieldAt M A P i (Vacuum.predict l M U)

def directDiff (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label) (F : ℝ)
    (i : Fin n) (U : Field (Cells.fine l M)) :=
  fineInput l M A P F i U - directCoarse l M A P F i U

def PureRead (p : Setup l τ k) (C a : ℝ) :=
  ∀ {M N : Shape} {Y : Field (Cells.fine l M) → ℝ} {F : ℝ}
    {T : Field N → Field (Cells.fine l M)} {d : ℕ},
    Arc p Y (l.val*F) T d → a*l.val^d ≤ l.val*F → 0 < F →
    ∀ {n : ℕ} (A : Locations n) (P : Fin n → Label) (i : Fin n),
      Rated p (address N A i) (fineInput l M A P F i ∘ T)
        (C*(l.val*F/l.val^d)^4) ∧
      Rated p (address N A i) (directDiff l M A P F i ∘ T)
        (C*(l.val*F/l.val^d)^4*(1/2:ℝ)^d)

lemma split_diff (l : ℕ+) (F τ : ℝ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (i : Fin n) (U : Field (Cells.fine l M)) :
    fineInput l M A P F i U - coarseInput l τ M A P F i U =
    directDiff l M A P F i U -
      price F * linkError l M A P (max (F/τ) 0) i U := by
  rw [marked_correction,directDiff,directCoarse,linkError,mul_add,sub_add_eq_sub_sub]

variable {T₆ : Field N → Field (Cells.fine l M)}

lemma rated_switch {α ε γ : ℝ} (c : 0 ≤ α) (b : 0 ≤ ε)
    (t : γ ≤ 1)
    (z : Rated p x₆ g α) (y : Rated p x₆ (fun U => g U - g₆ U) ((α+ε)*γ)) :
    Rated p x₆ g₆ (α+(α+ε)) := by
  have k := (z.minus y).relax (add_le_add_right
    (mul_le_of_le_one_right (add_nonneg c b) t) α)
  simpa only [sub_sub_cancel] using k

lemma compare_rates (p : Setup l τ k) (e : 0 ≤ D₁)
    (x : Rated p x₆ g (C*V^4*(1/2:ℝ)^q))
    (y : Rated p x₆ g₆ (D₁*V^4*(1/4:ℝ)^q)) :
    Rated p x₆ (fun U => g U - g₆ U) ((C*V^4+D₁*V^4)*(1/2:ℝ)^q) := by
  rw [add_mul]
  exact (x.minus y).relax (add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1/2) _)
    (by positivity)) _)

theorem PureRead.switch (c : 0 ≤ C) (e : 0 ≤ D₁)
    (x : PureRead p C a) (w : NoiseRate p D₁ b) :
    ArcRead p (C+(C+D₁)) (max a b) := by
  intro M N Y F T d path z f n A P i r
  rw [max_mul_of_nonneg _ _ (by positivity)] at z
  obtain ⟨z₁,z₂⟩ := max_le_iff.mp z
  obtain ⟨u,y⟩ := x path z₁ f A P r
  have t := w path z₂ f A P r
  let H := (l.val*F/l.val^d)^4
  have g : Rated p (address N A r)
      (fun U => fineInput l M A P F r (T U) - coarseInput l τ M A P F r (T U))
      ((C*H+D₁*H)*(1/2:ℝ)^d) := by
    simp only [split_diff]
    exact compare_rates p e y t
  have a₀ : 0 ≤ C*H := by unfold H; positivity
  have a₁ : 0 ≤ D₁*H := by unfold H; positivity
  rw [add_mul C (C+D₁),add_mul C D₁]
  simp only [Function.comp_def,insertion,switched]
  split
  next h =>
    rw [if_neg h.ne,mul_one]
    exact u.relax (le_add_of_nonneg_right (add_nonneg a₀ a₁))
  next h =>
    split
    · exact g.relax (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left a₀) (by positivity))
    rw [mul_one]
    exact rated_switch (g₆:=coarseInput l τ M A P F r ∘ T) (γ:=(1/2:ℝ)^d) a₀ a₁ (pow_le_one₀ (by norm_num) (by norm_num)) u g

def PureTests (p : Setup l τ k) :=
  ∃ B C a : ℝ, 1 ≤ B ∧ 8 ≤ C ∧ 0 < a ∧ ArcDecay p B a ∧ PureRead p C a

theorem PureTests.intervals (ht : 0 < τ) (h : Narrow l p.t)
    (x : PureTests p) : IntervalTests p := by
  obtain ⟨B,C,a,b,y,z,d,w⟩ := x
  obtain ⟨D,e,u⟩ := ArcDecay.noise h d b ht
  let a' := max a (max 1 (l.val*τ))
  refine ⟨B,C+(C+D),max a a',b,by linarith,lt_max_of_lt_left z,?_,
    PureRead.switch (by linarith) e.le w u⟩
  intro M N Y F T q path g
  exact d path ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans g)

#print axioms split_diff
#print axioms rated_switch
#print axioms compare_rates
#print axioms PureRead.switch
#print axioms PureTests.intervals

end YMCS.Marked.XJ.Match.Compatible
