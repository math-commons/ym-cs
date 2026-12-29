import SignedFiveMarchReady
/-! The signed estimate for every fixed depth, uniformly over all matching histories. -/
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

variable {C : Channel q.sides M}

theorem march_induction (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n d : ℕ)
    (a : 3 ≤ r) (b : 0 < c) (v : c ≤ 1/4) (j : ℕ) :
    ∃ w : ℕ, ∀ᶠ q in approach thermalNode L, ∀ (M : Shape) (C : Channel q.sides M),
      March o τ q d C → Equipped q k C r c w n j := by
  induction d generalizing r c j with
  | zero =>
    refine ⟨initialFee r n j,?_⟩
    filter_upwards [start_grid k h a b n j] with q z M C g
    cases g
    exact z
  | succ d ih =>
    have g : 3 ≤ distanceIn o r := by
      have y := o.pos
      unfold distanceIn reachFace reach
      omega
    have u := mul_pos (portion_pos o) b
    obtain ⟨w,e⟩ := ih g u ((mul_le_of_le_one_left b.le (fraction_small o)).trans v) (j+1)
    refine ⟨w,?_⟩
    filter_upwards [e,(spacing L).eventually (gt_mem_nhds zero_lt_one),
      (beta_large L).eventually (eventually_gt_atTop 1),
      radius_at_scale L (o^(d+1)) v,scale_budget L (o^(d+1)) p u r w,
      spare_power L (Real.exp 1) j] with q z y g₀ m₀ u₀ t₀ M C h₀
    have x := h₀.count
    cases h₀ with
    | next f i =>
      exact (z _ _ f).advance y.le (by omega) (fraction_pos g₀ b).le m₀ i (u₀ _ x) t₀

end YMCS.Marked.Shell.LocalPhase
end
