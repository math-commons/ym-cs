import SeparatedRead
/-!
# Taking the short-distance limit before raising the stopping grid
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


variable {U : Filter α} {Y₁ Y₂ : α → ℂ}

def Realized (n : ℕ) (U : Filter α) (Y₁ Y₂ : α → ℂ) : Prop :=
  ∃ R δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∃ᶠ F : ℝ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in U, ∃ (t : StartMark n) (v : Fin n → ℂ),
        Arrival R δ F K ε t v ∧ (∀ j, ‖t.read {j} - Y₁ x‖ ≤ ε) ∧ ‖t.read univ - Y₂ x‖ ≤ ε

theorem Realized.tendsto (a : Realized n U Y₁ Y₂) (e : n ≤ 8) :
    Tendsto (fun x => Y₂ x - (Y₁ x)^n) U (𝓝 0) := by
  obtain ⟨R,δ,K,h,g,many⟩ := a
  rw [Metric.tendsto_nhds]
  intro b hb
  have f := factorCost_pos n g
  let η := min (1/3) (b / (2 * factorCost n K))
  have o : 0 < η := lt_min (by norm_num) (by positivity)
  have sm : 3 * η ≤ 1 := by linarith only [min_le_left (1/3:ℝ) (b/(2 * factorCost n K))]
  have goal : factorCost n K * η < b := by
    have u : η ≤ b/(2*factorCost n K) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * factorCost n K)).mp u,hb]
  obtain ⟨F,sample,u,small⟩ := (many.and_eventually
    (((decay_zero h).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      ((price_zero h n R).eventually (ge_mem_nhds o)))).exists
  let ε := η / variation R δ F
  have vp := variation_pos R δ F
  have pos : 0 < ε := div_pos o vp
  have less : ε ≤ η :=
    div_le_self o.le (le_add_of_nonneg_right (exp_pos _).le)
  have ok : ε * variation R δ F ≤ η := (div_mul_cancel₀ _ vp.ne').le
  filter_upwards [sample ε pos] with x hx
  obtain ⟨t,v,a,one,all⟩ := hx
  rw [dist_zero_right]
  exact lt_of_le_of_lt (estimate h u g pos.le e a o sm small ok
    (fun j => (one j).trans less) (all.trans less)) goal

#print axioms Realized.tendsto

end Separated
end YMCS.Marked.XJ.Match.Compatible
