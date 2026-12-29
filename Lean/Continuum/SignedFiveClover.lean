import SignedFiveWindow
/-! A local plaquette window around the actual clover, with signed renormalization. -/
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


variable {v u : ℝ}

def palm (N : Shape) (β : ℝ) (p : Label) :=
  fun U : Field N => Y β U (pivot N) p

lemma palm_box (h : Wide N) (b : 0 < β) (p : Label) :
    Box 7 (fun U => palm N β p U / (β:ℂ)) := by
  refine ⟨((Y_continuous _ _ _).div_const _).measurable,?_,?_⟩
  · intro U
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,div_le_one b]
    exact Y_bound b.le _ _ _
  intro U V e
  have z : inner (input U) = inner (input V) := by
    funext x
    refine e _ _ fun d => ?_
    change (((x.1.2 d).val : ZMod (N d).val)).val < 7
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (x.1.2 d).isLt
  rw [palm,palm,← on_field h,← on_field h,inserted,inserted,z]

lemma expect_div (F : Field N → ℂ) (β : ℝ) (k : ℤ) (z : ℂ) :
    expectation β k (fun U => F U / z) = expectation β k F / z := by
  simp only [expectation,← mul_div_assoc,integral_div]
  ring

lemma kept_div (F : Field N → ℂ) (β : ℝ) (k : ℤ) (m : ℕ) (v : ℝ) (z : ℂ) :
    afterCut β k m v (fun U => F U / z) = afterCut β k m v F / z := by
  simp only [afterCut,retained,← mul_div_assoc,integral_div]
  ring

def keptMean (N : Shape) (β : ℝ) (k : ℤ) (m : ℕ) (v : ℝ) (p : Label) :=
  afterCut β k m v (palm N β p)

lemma LocalCut.mean (q : LocalCut N β k r m v u) (d : 7 ≤ r) (h : Wide N)
    (b : 0 < β) (p : Label) (x : Site N) :
    ‖keptMean N β k m v p - target β k p x‖ ≤ 6*u*β := by
  have t := q.change _ ((palm_box h b p).grow d)
  rw [kept_div,expect_div,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,
    div_le_iff₀ b] at t
  rw [target_const β k p x (pivot N)]
  exact t

end YMCS.Marked.Shell.LocalPhase
end
