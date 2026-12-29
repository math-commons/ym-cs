import SignedFiveScaleRoom
/-! Polynomial noise costs are affordable at every fixed scale on any smaller torus grid. -/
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

theorem scale_noise (L : Period) (o : ℕ+) (p : 0 < τ) (u : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M : Shape, Forest.count M ≤ Forest.count q.sides →
      noiseCost M (cooling o q/τ) (fractionCut q c) ≤ q.a^j := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨V,g⟩ := exists_gt (MarkFlow.boxRatio L)
  filter_upwards [(MarkFlow.ratio_limit x).eventually (gt_mem_nhds g),
    (beta_large L).eventually (portion_noise (mul_pos (show (0:ℝ) < o.val by positivity) p)
      u V (↑(j+1:ℕ))), (beta_large L).eventually (inverse_scale 1 j)] with q a b d M e
  have m : Forest.count q.sides ≤ V * beta 1 q.a ^ 3 :=
    (div_le_iff₀ (pow_pos (beta_pos q) _)).mp a.le
  rw [cooling,div_div]
  refine ((b M (e.trans m)).trans d).trans_eq ?_
  have h := q.pos
  rw [beta,mul_one]
  norm_num

lemma scale_budget (L : Period) (o : ℕ+) (p : 0 < τ) (u : 0 < c) (r w : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ M : Shape, Forest.count M ≤ Forest.count q.sides →
      walkFee q r w * noiseCost M (cooling o q/τ) (fractionCut q c) ≤ 1 := by
  filter_upwards [scale_noise L o p u (4*w*(volumeSlots r+1))] with q h M e
  rw [walkFee,surcharge,inv_mul_le_iff₀ (pow_pos q.pos _),mul_one]
  exact h _ e

end YMCS.Marked.Shell.LocalPhase
end
