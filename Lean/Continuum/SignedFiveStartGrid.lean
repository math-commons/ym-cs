import SignedFiveStartShield
import SignedFiveSoundGrid
/-! Uniform starting bounds on all sufficiently fine physical grids. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

def fractionCut (q : Mesh 1) (c : ℝ) := c * MarkFlow.radius (beta 1 q.a)

lemma beta_large (L : Period) : Tendsto (fun q : Mesh 1 => beta 1 q.a) (approach thermalNode L)
    atTop := by
  exact (cool_limit (L:=L) 1).congr (fun q => by simp [cooling])

lemma fraction_pos (a : 1 < beta 1 q.a) (p : 0 < c) : 0 < fractionCut q c :=
  mul_pos p (div_pos (pow_pos (Real.log_pos a) _) (beta_pos q))

lemma expand_block {f : Probe} (h : block m 2 f) (a : m ≤ r) : block r 2 f :=
  fun U V e => h U V fun x i b d => e x i (b.trans a) (fun j => (d j).trans_le a)

theorem start_grid (k : ℤ) (h : L ∈ sizes) (a : 3 ≤ r) (p : 0 < c) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ (S : Finset (Site q.sides)) (f : Site q.sides → Probe),
      S.card ≤ n → (∀ i ∈ S, block 7 2 (f i)) →
      Protected q k r (fractionCut q c) (initialFee r n j) j (inserted S f) := by
  have e := patch_ready k h zero_lt_one (div_pos p (divisor_pos (2*r+1)))
    (show 0 < 2*r+1+1 by omega) (show 0 < 2*r+1 by omega) (quietPower (2*r+1+1) n j)
  filter_upwards [e,arbitrary_tall h (2*r+1+1),(spacing L).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),(beta_large L).eventually
      (eventually_gt_atTop 1)] with q g b d u S f m₀ y
  exact start_shield (g.response_estimates (by linarith)) d.le (fraction_pos u p) b
    (by rw [div_one]; exact le_rfl) m₀ (fun i l => expand_block (y i l) (by omega))

end YMCS.Marked.Shell.LocalPhase
end
