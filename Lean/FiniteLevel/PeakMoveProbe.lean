import PeakMoveWidth
/-!
# The negative test is a legitimate local perturbation with a fixed derivative price
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}

lemma shade_step (o x : Site M) (hh : 0 < h) (hr : 0 < R) (hn : 0 < N) (i : Axis) :
    |shade (radius h o) R N (Torus.step x i) - shade (radius h o) R N x| ≤ h/R := by
  rw [shade,shade,← mul_sub,← sum_sub_distrib]
  have e := (radius_radial hh o).step x i
  exact average hn (fun k => ramp (geo R k) (radius h o (Torus.step x i)) -
    ramp (geo R k) (radius h o x)) (fun k _ => (ramp_lip (geo_pos hr k) e).trans
      (div_le_div_of_nonneg_left hh.le hr (geo_le hr k)))

def trialCost (R t : ℝ) := 42/t + 1/R

theorem Width.smooth (p : Width U h t n) (cap : Cap U h)
    (hh : 0 < h) (ht : 0 < t) (sm : t ≤ 1) (hr : 0 < R) (hn : 0 < N) (o : Site M) :
    SmoothProbe U h (trialCost R t) (probe o h R N (trial U h n)) := by
  let χ := shade (radius h o) R N
  let F := trial U h n
  have e (i : Axis) (x : Site M) : ‖F i x‖ ≤ 1 :=
    (norm_le_pi_norm (F i) x).trans (p.size i)
  have s₀ (x : Site M) : |χ x| ≤ 1 := shade_small _ _ hn _
  constructor
  · intro i x
    change ‖χ x • F i x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (s₀ _)).trans (e _ _)
  intro i j x
  let y := Torus.step x i
  have d : ‖direct U i (F j) x - F j x‖ ≤ h*(42/t) :=
    (norm_le_pi_norm _ x).trans (p.shifted cap hh ht sm i j)
  have b : |χ y - χ x| ≤ h/R := shade_step o x hh hr hn i
  have eq : transport U i (band χ F j) x - band χ F j x =
      χ y • (direct U i (F j) x - F j x) + (χ y - χ x) • F j x := by
    rw [band,transport_at,cut_at,cut_at,map_smul,direct_at]
    unfold y
    module
  unfold probe
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have p₀ := (mul_le_of_le_one_left (norm_nonneg _) (s₀ y)).trans d
  have p₁ := (mul_le_of_le_one_right (abs_nonneg _) (e j x)).trans b
  exact (add_le_add p₀ p₁).trans_eq (by unfold trialCost; ring)

#print axioms shade_step
#print axioms Width.smooth

end YMCS.Peak.Lattice
