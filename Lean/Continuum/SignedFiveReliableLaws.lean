import SignedFiveAccurateTest
/-! Control in the retained law after renormalizing by its own mass. -/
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

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

lemma Retains.change {X : Comparison.Test q.sides} (v : Retains k q X n j)
    {x : Fin n → Site q.sides} {A : Fin n → Field q.sides → ℂ}
    (a : ∀ i, Box 7 (A i)) (d : q.a^(j+1) ≤ 1/2)
    (b : ‖Torus.expectation (beta 1 q.a) k (scatter x A)‖ ≤ C) :
    ‖filteredLaw (beta 1 q.a) k X (scatter x A) - Torus.expectation (beta 1 q.a) k (scatter x A)‖ ≤
      2*(C*q.a^(j+1)+q.a^(j+1)) := by
  let H := scatter x A
  have e := weigh_split (beta 1 q.a) k X (F:=H) (scatter_meas (fun i => (a i).meas))
    (scatter_small (fun i => (a i).small))
  have r := one_quotient (Torus.expectation (beta 1 q.a) k H)
    (weigh (beta 1 q.a) k X.rest H) _ (v.mass.trans d)
  rw [← e,sub_sub_cancel,sub_sub_cancel,e] at r
  exact r.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul b v.mass (norm_nonneg _) ((norm_nonneg _).trans b)) (v x A a)) (by norm_num))

theorem Reliable.ready (p : Reliable k R) (h : L ∈ sizes) (w : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ x : Fin n → Site q.sides, Nearby (beta 1 q.a) k x
        (filteredLaw (beta 1 q.a) k (R q)) C (q.a^(j+1)) := by
  obtain ⟨B,b,r₀⟩ := all_products k h w
  let C := baseBound n B
  refine ⟨C,base_ge _ b.le,fun j => ?_⟩
  filter_upwards [r₀,p L h n (j+1),
    (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    spare_power L (2*(C+1)) j] with q r g a d x
  refine ⟨fun _ v => r.raw x v,fun A v => ?_⟩
  have b₀ : q.a^(j+1+1) ≤ 1/2 :=
    (pow_le_of_le_one q.pos.le (by linarith) (by omega)).trans a.le
  refine (g.change v b₀ (r.raw x v)).trans ?_
  rw [mul_assoc,add_mul,one_mul] at d
  exact d

end YMCS.Marked.Shell.LocalPhase
end
