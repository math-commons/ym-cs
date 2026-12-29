import SeparatedTrace
/-!
# Quantitative product stability for complex readings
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



namespace Separated


variable {ι : Type} {u v : ι → ℂ} {K ε : ℝ}

lemma product_error (T : Finset ι) (k : 1 ≤ K) (e : 0 ≤ ε)
    (a : ∀ i, ‖u i‖ ≤ K) (b : ∀ i, ‖v i‖ ≤ K) (h : ∀ i, ‖u i-v i‖ ≤ ε) :
    ‖∏ i ∈ T, u i - ∏ i ∈ T, v i‖ ≤ T.card * K^T.card * ε := by
  have k₀ := zero_le_one.trans k
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have size : ‖∏ j ∈ S, v j‖ ≤ K^S.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => b j)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have y := mul_le_mul (a i) ih (norm_nonneg _) k₀
    have z := mul_le_mul (h i) size (norm_nonneg _) e
    have x := mul_le_mul_of_nonneg_left k (mul_nonneg e (pow_nonneg k₀ S.card))
    rw [show u i * ∏ j ∈ S, u j - v i * ∏ j ∈ S, v j =
      u i * ((∏ j ∈ S, u j) - ∏ j ∈ S, v j) + (u i - v i) * ∏ j ∈ S, v j by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,pow_succ]
    linarith only [x,y,z]

def modProd (n : ℕ) (K : ℝ) := (n:ℝ) * K^n

lemma modProd_pos (n : ℕ) (k : 1 ≤ K) : 0 ≤ modProd n K :=
  mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans k) n)

lemma full_product {f g : Fin n → ℂ} (k : 1 ≤ K) (e : 0 ≤ ε)
    (a : ∀ i, ‖f i‖ ≤ K) (b : ∀ i, ‖g i‖ ≤ K) (h : ∀ i, ‖f i-g i‖ ≤ ε) :
    ‖∏ i, f i - ∏ i, g i‖ ≤ modProd n K * ε := by
  simpa only [card_univ,Fintype.card_fin,modProd] using product_error univ k e a b h

#print axioms product_error
#print axioms modProd_pos
#print axioms full_product

end Separated
end YMCS.Marked.XJ.Match.Compatible
