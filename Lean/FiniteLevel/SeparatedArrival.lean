import SeparatedTerminal
/-!
# One refinement with a common signed law for every observed packet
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


variable {ε K : ℝ} {v : Fin n → ℂ} {t : StartMark n}

inductive Arrival (R δ F K ε : ℝ) (t : StartMark n) (v : Fin n → ℂ) : Prop where
  | land {i m₀ : ℕ} {M N : Shape} {k : ℤ} {l : ℕ+} {τ γ ξ A₀ C ρ : ℝ}
      {p : Setup l τ k} {W₀ : Laws N} {I J : Laws M} {Y : Field M → ℝ}
      {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J} {ψ : Fin n → Field M → ℂ}
      (route : Travel δ path t ψ) (e : 2 ≤ l.val) (z : 0 < ρ) (rate : δ ≤ reduced l ρ/8)
      (inside : Inner p m₀) (room : PacketRoom p A₀ C R δ 0 0 M F) (tall : Forest.Tall m₀ M)
      (size : ∀ j U, ‖ψ j U‖ ≤ K) (offset : ∀ j, ‖v j‖ ≤ K)
      (osc : ∀ j U, ‖ψ j U - v j‖ ≤ ε) : Arrival R δ F K ε t v

def variation (R δ F : ℝ) := 1 + exp (R + δ*F)

lemma variation_pos (R δ F : ℝ) : 0 < variation R δ F := by
  unfold variation
  positivity

theorem Arrival.control (a : Arrival R δ F K ε t v) (hn : n ≤ 8)
    (h : 0 < δ) (u : decay δ F ≤ 1/2) (g : 1 ≤ K) (b : 0 ≤ ε) :
    (∀ j, ‖v j‖ ≤ K) ∧
    (∀ j, ‖t.read {j} - v j‖ ≤ price n R δ F + ε * variation R δ F) ∧
    ‖t.read univ - ∏ j, v j‖ ≤ price n R δ F + modProd n K * (ε * variation R δ F) := by
  cases a with
  | @land i m₀ M N k l τ γ ξ A₀ C ρ p W₀ I J Y path ψ route e z rate inside room tall size offset osc =>
    have f (T) := route.compare hn e z h rate inside T room tall u
    refine ⟨offset,fun j => ?_,?_⟩
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (raw I ψ {j}) _).trans
        (add_le_add (f _) (terminal_single path.here z room b route.bounded osc j))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (raw I ψ univ) _).trans
      (add_le_add (f _) (terminal_product path.here z room b g route.bounded size offset osc))

#print axioms variation_pos
#print axioms Arrival.control

end Separated
end YMCS.Marked.XJ.Match.Compatible
