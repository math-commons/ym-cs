import WModeSingle
/-! Finite odd frequency control, uniform in the grid and allowing aliased frequencies. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

def Controls (P : C(Area,ℂ)) :=
  ∃ (S : Finset Index) (B : ℝ), 0 < B ∧ (∀ m ∈ S, Odd (m 0)) ∧
    ∀ (N : Shape) (K g : Plane.Base N → ℂ), (∑ x, ‖g x‖) ≤ 1 →
      ∀ δ : ℝ, 0 ≤ δ → (∀ m ∈ S, ‖coefficient K (character N m)‖ ≤ δ) →
        ‖against K g P‖ ≤ B*δ

lemma against_add (K g : Plane.Base N → ℂ) (P Q : C(Area,ℂ)) :
    against K g (P+Q : C(Area,ℂ)) = against K g P + against K g Q := by
  simp only [against,weights,contrast,stencil,ContinuousMap.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma against_smul (K g : Plane.Base N → ℂ) (P : C(Area,ℂ)) (a : ℂ) :
    against K g (a • P : C(Area,ℂ)) = a * against K g P := by
  simp only [against,weights,contrast,stencil,ContinuousMap.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem control {P : C(Area,ℂ)} (e : P ∈ polynomials) : Controls P := by
  induction e using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m,rfl⟩ := h
    by_cases z : Odd (m 0)
    · refine ⟨{m},2,by norm_num,by simpa,?_⟩
      intro N K g l δ d b
      rw [tone_pair,norm_mul]
      have a : ‖1 - wave m half‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [wave_norm,norm_one];norm_num)
      exact mul_le_mul a ((single_bound (character N m) K l).trans (b m (mem_singleton_self m)))
        (by positivity) (by norm_num)
    have w : Even (m 0) := by exact (Int.even_or_odd _).resolve_right z
    refine ⟨∅,1,by norm_num,by simp,?_⟩
    intro N K g _ δ d _
    simpa only [tone_pair,wave_even w,sub_self,zero_mul,norm_zero,one_mul] using d
  | zero =>
    refine ⟨∅,1,by norm_num,by simp,?_⟩
    intro N K g _ δ d _
    simpa [against,stencil,weights,contrast] using d
  | add x y _ _ i j =>
    obtain ⟨S,A,a,h,i⟩ := i
    obtain ⟨T,B,b,w,j⟩ := j
    refine ⟨S ∪ T,A+B,by positivity,fun m e => (mem_union.mp e).elim (h m) (w m),?_⟩
    intro N K g l δ d z
    rw [against_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (i N K g l δ d fun m e => z m (mem_union_left _ e))
      (j N K g l δ d fun m e => z m (mem_union_right _ e)))
  | smul a x _ i =>
    obtain ⟨S,B,b,h,i⟩ := i
    refine ⟨S,(‖a‖+1)*B,by positivity,h,?_⟩
    intro N K g l δ d z
    rw [against_smul,norm_mul,mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (i N K g l δ d z)
      (norm_nonneg _) (by positivity)

#print axioms control

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
