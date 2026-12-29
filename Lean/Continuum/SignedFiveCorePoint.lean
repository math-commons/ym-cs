import SignedFiveFlatWord
import SignedFiveFirst
/-! The one-point mean at any site in the separately normalized restricted theory. -/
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

def flatTarget (β : ℝ) (k : ℤ) (t : ℝ) (p : Label) (x : Site N) :=
  coreLaw β k t (fun U => Y β U x p)

lemma Nearby.entry (q : Nearby β k x J C u) (w : Wide N) (g : 0 < β)
    (d : HomDiv J) (p : Fin n → Label) (i : Fin n) :
    ‖J (fieldAt x β p i) - target β k (p i) (x i)‖ ≤ u*β := by
  have z := q.close _ (isolated_box (A:=basis N β p) (fun j => palm_box w g _) i)
  rw [as_marginal,at_one,d _ _,expect_div,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg g.le,div_le_iff₀ g] at z
  exact z

theorem flat_target_rate (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t → ∀ (P : Label) (x : Site q.sides),
        ‖flatTarget (beta 1 q.a) k t P x - target (beta 1 q.a) k P x‖ ≤ q.a^(j+1)*beta 1 q.a := by
  obtain ⟨C,_,a⟩ := core_ready k h p y (show 0 < 1 by decide)
  filter_upwards [a j,wide_eventually h] with q g w t z P x
  exact (g (fun _ => x) t z).entry w (beta_pos q) (core_div _ _ _) (fun _ => P) 0

end YMCS.Marked.Shell.LocalPhase
end
