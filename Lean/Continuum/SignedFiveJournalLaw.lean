import SignedFiveJournal
/-! Uniform propagation with a fixed number of new insertions available at each step. -/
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

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

lemma distance_more (o : ℕ+) (r : ℕ) : r ≤ distanceIn o r :=
  (Nat.le_mul_of_pos_right _ o.pos).trans (Nat.le_add_right _ _)

theorem journal_law (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (m d : ℕ)
    (a : 1 ≤ r) (l : R ≤ r) (b : 0 < c) (v : c ≤ 1/4) (j n : ℕ) :
    ∃ w : ℕ, ∀ᶠ q in approach thermalNode L, ∀ (M : Shape) (C : Channel q.sides M)
      (F G : Field M → ℂ), Journal o τ q k R m d C F G →
      Mirror q r (fractionCut q c) w n j F G := by
  induction d generalizing r c j n with
  | zero =>
    refine ⟨initialFee r (n+m) j,?_⟩
    filter_upwards [mirror_grid k h r b (n+m) j] with q z M C F G g
    cases g with
    | initial e => exact z.add (e.more l le_rfl)
  | succ d ih =>
    have u := mul_pos (portion_pos o) b
    obtain ⟨w,e⟩ := ih (distance_pos o r) (l.trans (distance_more o r))
      u ((mul_le_of_le_one_left b.le (fraction_small o)).trans v) (j+1) (n+m)
    refine ⟨w,?_⟩
    filter_upwards [e,(spacing L).eventually (gt_mem_nhds zero_lt_one),
      (beta_large L).eventually (eventually_gt_atTop 1),
      radius_at_scale L (o^(d+1)) v,scale_budget L (o^(d+1)) p u r w,
      spare_power L (Real.exp 1) j] with q z y g₀ m₀ u₀ t₀ M C F G h₀
    have x := u₀ _ h₀.march.count
    cases h₀ with
    | record f i a₀ =>
      have r₀ := z _ _ _ _ f
      rw [fraction_mul] at r₀ x
      exact (r₀.step f.integrable.1 f.integrable.2 y.le a (fraction_pos g₀ b).le m₀ i x t₀).add
        (a₀.more l le_rfl)

end YMCS.Marked.Shell.LocalPhase
end
