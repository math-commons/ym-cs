import SignedFiveChangedWord
import SignedFiveCoreReady
/-! Restrict the entire box, normalize, recenter there, and restore the physical scale. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

def flatWord (k : ℤ) (p : Fin n → Label) (t : ℝ) (o : Observation 1 n) :=
  changedIntrinsic (beta 1 o.grid.a) (coreLaw (beta 1 o.grid.a) k t) o.node p / (o.grid.a:ℂ)^(3*n)

theorem Nearby.word {o : Observation 1 n} {j : ℕ}
    {J : (Field o.grid.sides → ℂ) → ℂ}
    (q : Nearby (beta 1 o.grid.a) k o.node J C (o.grid.a^(j+4*n+1))) (b : 1 ≤ C)
    (a : o.grid.a ≤ 1) (d : HomDiv J) (h : Wide o.grid.sides) (p : Fin n → Label) :
    ‖changedIntrinsic (beta 1 o.grid.a) J o.node p / (o.grid.a:ℂ)^(3*n) -
      localRead k p o‖ ≤ wordFactor n C * o.grid.a^(j+1) := by
  have y := q.clovers b (pow_le_one₀ o.grid.pos.le a) d h (beta_pos o.grid) p
  rw [← array_local,array_raw,avg_div,← sub_div,norm_div,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg o.grid.pos.le]
  exact (div_le_div_of_nonneg_right y (pow_pos o.grid.pos _).le).trans_eq (word_scale C j n _)

theorem flat_word_rate (k : ℤ) (h : L ∈ sizes) (w : 0 < n) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ o : Observation 1 n, o.grid = q → ∀ (P : Fin n → Label) (t : ℝ),
        c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
          ‖flatWord k P t o - localRead k P o‖ ≤ q.a^(j+1) := by
  obtain ⟨C,b,r₀⟩ := core_ready k h p y w
  filter_upwards [r₀ (j+1+4*n),wide_eventually h,(spacing L).eventually
    (gt_mem_nhds zero_lt_one),spare_power L (wordFactor n C) j] with q r g a d o e P t z
  subst q
  exact ((r o.node t z).word b a.le (core_div _ _ _) g P).trans d

end YMCS.Marked.Shell.LocalPhase
end
