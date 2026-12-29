import ProbePhysical

/-!
# Adding independent high variables preserves every normalized probe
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

variable {ι Λ : Type} [Fintype ι] [Fintype Λ]


lemma mode_rename (a : 0 < r) (e : ι ≃ Λ) (h : (ι → Colour.Triple) → ℂ) :
    (∫ x : Λ → Colour.Triple, h (x ∘ e) ∂Conditioned.product volume r) =
      ∫ x, h x ∂Conditioned.product volume r := by
  haveI := Conditioned.prob (volume : Measure Colour.Triple) a
  have t := measurePreserving_piCongrLeft (α:=fun _ : Λ => Colour.Triple)
    (fun _ => Conditioned.law volume r) e
  unfold Conditioned.product
  rw [← t.integral_comp' (fun x => h (x ∘ e))]
  refine integral_congr_ae (Eventually.of_forall fun X => congrArg h ?_)
  exact funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => Colour.Triple) e X i

lemma mode_discard (a : 0 < r) (p : Λ → Prop) [DecidablePred p]
    (h : (Subtype p → Colour.Triple) → ℂ) :
    (∫ x : Λ → Colour.Triple, h (x ∘ Subtype.val) ∂Conditioned.product volume r) =
      ∫ x, h x ∂Conditioned.product volume r := by
  haveI := Conditioned.prob (volume : Measure Colour.Triple) a
  have t := measurePreserving_piEquivPiSubtypeProd (α:=fun _ : Λ => Colour.Triple)
    (fun _ => Conditioned.law volume r) p
  unfold Conditioned.product
  exact (t.integral_comp' (fun z => h z.1)).trans (by rw [integral_fun_fst]; simp)

lemma mode_project (a : 0 < r) (e : ι ↪ Λ) (h : (ι → Colour.Triple) → ℂ) :
    (∫ x : Λ → Colour.Triple, h (x ∘ e) ∂Conditioned.product volume r) =
      ∫ x, h x ∂Conditioned.product volume r := by
  let g := Equiv.ofInjective e e.injective
  exact (mode_discard a (fun x => x ∈ Set.range e) (fun z => h (z ∘ g))).trans
    (@mode_rename r ι {x // x ∈ Set.range e} _ (Subtype.fintype _) a g h)

lemma mode_normalized (a : 0 < r) (e : ι ↪ Λ) (h D : (ι → Colour.Triple) → ℂ)
    (Z : (Λ → Colour.Triple) → ℂ) (b : ℂ) (z : b ≠ 0)
    (eq : ∀ X ∈ Gibbs.box Λ r, D (X ∘ e) = b*Z X) :
    (∫ x, TiltProduct.law (Conditioned.product volume r) D x * h x ∂Conditioned.product volume r) =
      ∫ X, TiltProduct.law (Conditioned.product volume r) Z X * h (X ∘ e)
        ∂Conditioned.product volume r := by
  have t : (∫ x, D x ∂Conditioned.product volume r) =
      b * ∫ X, Z X ∂Conditioned.product volume r := by
    rw [← mode_project a e D,← integral_const_mul]
    exact integral_congr_ae ((Gibbs.cube (I:=Λ) (volume : Measure Colour.Triple) a).full.mono eq)
  rw [← mode_project a e (fun x => TiltProduct.law (Conditioned.product volume r) D x * h x)]
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Λ) (volume : Measure Colour.Triple) a).full] with X hx
  rw [TiltProduct.law,TiltProduct.law,t,eq X hx,mul_div_mul_left _ _ z]

#print axioms mode_rename
#print axioms mode_discard
#print axioms mode_project
#print axioms mode_normalized

end YMCS.Marked.XJ.Match.Compatible
