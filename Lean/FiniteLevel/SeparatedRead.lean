import SeparatedArrival
/-!
# Error on the product of identical pair readings at a fixed stopping grid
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


variable {ε K η : ℝ} {v : Fin n → ℂ} {t : StartMark n} {y₁ y₂ : ℂ}

def factorCost (n : ℕ) (K : ℝ) := 2 + modProd n K + 3 * modProd n (K+1)

lemma factorCost_pos (n : ℕ) (g : 1 ≤ K) : 0 < factorCost n K := by
  unfold factorCost
  linarith only [modProd_pos n g,modProd_pos n (by linarith : 1 ≤ K+1)]

lemma estimate (h : 0 < δ) (u : decay δ F ≤ 1/2) (g : 1 ≤ K) (b : 0 ≤ ε)
    (hn : n ≤ 8) (a : Arrival R δ F K ε t v)
    (o : 0 < η) (sm : 3*η ≤ 1) (s : price n R δ F ≤ η)
    (bound : ε * variation R δ F ≤ η)
    (one : ∀ j, ‖t.read {j} - y₁‖ ≤ η) (all : ‖t.read univ - y₂‖ ≤ η) :
    ‖y₂ - y₁^n‖ ≤ factorCost n K * η := by
  obtain ⟨size,singles,full⟩ := a.control hn h u g b
  have err (j) : ‖v j - y₁‖ ≤ 3*η := by
    have p := norm_sub_le_norm_sub_add_norm_sub (v j) (t.read {j}) y₁
    rw [norm_sub_rev (v j) (t.read {j})] at p
    linarith only [p,singles j,s,bound,one j]
  have cap (_j : Fin n) : ‖y₁‖ ≤ K+1 := by
    have d := norm_sub_norm_le y₁ (v _j)
    rw [norm_sub_rev] at d
    linarith only [d,err _j,sm,size _j]
  have kg : 1 ≤ K+1 := by linarith
  have pr := full_product (g:=fun _ : Fin n => y₁) kg (by positivity : 0 ≤ 3*η)
      (fun j => (size j).trans (by linarith : K ≤ K+1)) cap err
  rw [prod_const,card_univ,Fintype.card_fin] at pr
  have x := norm_sub_le_norm_sub_add_norm_sub y₂ (t.read univ) (y₁^n)
  rw [norm_sub_rev y₂ (t.read univ)] at x
  have y := norm_sub_le_norm_sub_add_norm_sub (t.read univ) (∏ j, v j) (y₁^n)
  unfold factorCost
  linarith only [x,y,all,full,pr,s,mul_le_mul_of_nonneg_left bound (modProd_pos n g)]

#print axioms factorCost_pos
#print axioms estimate

end Separated
end YMCS.Marked.XJ.Match.Compatible
