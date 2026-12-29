import SignedFiveSiteCard
import SignedFiveThroughDepth
/-! A hard exclusion over the entire cell family, with no restriction on the number selected. -/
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


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

variable {X₀ : ι → Comparison.Test N} {T : Field N → ℂ} {Z₀ : ℂ}

lemma small_cost (j : ℕ) (g : q.a ≤ 1) (p : 2*Forest.count q.sides*q.a^4 ≤ 1)
    {A : Finset ι} (s : (A.card:ℝ) ≤ Forest.count q.sides) :
    cheap A (q.a^(4+(j+1))) ∧ 2*A.card*1*q.a^(4+(j+1)) ≤ q.a^(j+1) := by
  have y := q.pos
  have u := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2)) (pow_pos y 4).le).trans p
  have t : 2*A.card*q.a^(4+(j+1)) ≤ q.a^(j+1) := by
    rw [pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_pos y _).le u
  rw [mul_one]
  exact ⟨t.trans (pow_le_one₀ y.le g),t⟩

theorem full_cut (k : ℤ) (h : L ∈ sizes) (r : ℕ) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (ι : Type) (x : ι → Index)
      (u : ι → Probe) (t : ℝ), c * MarkFlow.radius (beta 1 q.a/l) ≤ t →
      Certified q.sides r t x u → ∀ A : Finset ι, ‖1 - cellLaw q k r x u ∅ A‖ ≤ q.a^(j+1) := by
  obtain ⟨δ,_,b⟩ := through_depth k h r p y
  filter_upwards [b (4+(j+1)),site_rate L,(spacing L).eventually (gt_mem_nhds zero_lt_one)]
    with q z w d I x u t v e A
  obtain ⟨a,g⟩ := small_cost j d.le w ((e 1 one_pos).card A)
  rw [← cell_start q k r x u]
  exact ((z I x u t v e).remove (blocks_pos _ q) A a).trans g

end YMCS.Marked.Shell.LocalPhase
end
