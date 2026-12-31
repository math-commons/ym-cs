import ParityMatrixTriple
import ParityResponseRead
/-!
# Two dimension-free estimates in the physical product coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
open YMCS.Conditioned
variable {f g h : (ι → Colour.Triple) → ℝ} {B C R : ℝ}

def pull (f : (ι → Colour.Triple) → ℝ) (z : Noise) := f z.ofLp

structure Test (f : (ι → Colour.Triple) → ℝ) (B : ℝ) : Prop where
  quad : QuadPoly (pull f)
  bound : ∀ x, |f x| ≤ B * ‖x‖^2

structure Small (h : (ι → Colour.Triple) → ℝ) (R : ℝ) : Prop where
  quad : QuadPoly (pull h)
  origin : pull h 0 = 0
  rows : Rows (pull h) R

theorem Test.relax (a : Test f B) (c : B ≤ C) : Test f C :=
  ⟨a.quad,fun x => (a.bound x).trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))⟩

theorem Test.sub (a : Test f B) (b : Test g C) : Test (fun z => f z - g z) (B+C) := by
  refine ⟨a.quad.sub b.quad,fun z => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (a.bound z) (b.bound z))

lemma cov_full (f g : (ι → Colour.Triple) → ℝ) :
    cov (stdGaussian Noise) (pull f) (pull g) = cov (full ι Colour.Triple) f g := by
  rw [cov,← full_eval (fun x => pull f x * pull g x),← full_eval (pull f),
    ← full_eval (pull g)]
  rfl

lemma third_full (h f g : (ι → Colour.Triple) → ℝ) :
    third (stdGaussian Noise) (pull h) (pull f) (pull g) =
      third (full ι Colour.Triple) h f g := by
  rw [third,show (fun x => pull f x * pull g x) = pull (fun x => f x * g x) from rfl,
    cov_full,cov_full,cov_full,← full_eval (pull f),← full_eval (pull g)]
  rfl

theorem Small.contract (u : Small h R) (r : 0 < R) (b : 0 ≤ B) (x : Test f B) :
    |cov (full ι Colour.Triple) h f| ≤ 6*B*R := by
  rw [← cov_full]
  exact general_cov u.quad u.origin r u.rows x.quad (fun z => x.bound z.ofLp) b

theorem Small.triple (u : Small h R) (r : 0 < R) (b : 0 < B)
    (x : Test f B) (y : Test g B) :
    |third (full ι Colour.Triple) h f g| ≤ 48*B^2*R := by
  rw [← third_full]
  exact general_third u.quad u.origin r u.rows x.quad y.quad
    (fun z => x.bound z.ofLp) (fun z => y.bound z.ofLp) b

#print axioms Test.sub
#print axioms Small.contract
#print axioms Small.triple
end Signs
end YMCS.Curvature.Block.Matching
end
