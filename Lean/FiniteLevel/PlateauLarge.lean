import PlateauVerdict
/-!
# Any thermal limit of finite rank enters the strict five-shape region at all large radii
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

lemma excess_limit (h : Uniform F z d)
    (a : t ∈ Set.Icc (1:ℝ) 3) (b : x ∈ Set.Icc (1:ℝ) 3) (c : y ∈ Set.Icc (1:ℝ) 3) :
    Tendsto (fun R => LimitRank.excess F z (t*R) (x*R) (y*R)) atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  filter_upwards [h 3 ε u,eventually_ge_atTop (0:ℝ)] with R w i
  have v {q : ℝ} (m : q ∈ Set.Icc (1:ℝ) 3) : q*R ∈ Set.Icc R (3*R) :=
    ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right m.1 i,
      mul_le_mul_of_nonneg_right m.2 i⟩
  rw [Real.dist_eq]
  exact w _ (v a) _ (v b) _ (v c)

theorem rank_limit (h : Uniform (Stress.rect P) z (log r)) (o : 0 < r)
    (a : t ∈ Set.Icc (1:ℝ) 3) (b : x ∈ Set.Icc (1:ℝ) 3) (c : y ∈ Set.Icc (1:ℝ) 3) :
    Tendsto (fun R => exp (normalize (Five.box P R) r t x y)) atTop (𝓝 (r:ℝ)) := by
  have m : (2:ℝ) ∈ Set.Icc (1:ℝ) 3 := by constructor <;> norm_num
  have v := ((excess_limit h a b c).add
    (((tendsto_const_nhds (x:=log r)).sub (excess_limit h m m m)).div_const 8
      |>.const_mul (t*x*y))).rexp
  rw [sub_self,zero_div,mul_zero,add_zero,exp_log (by positivity)] at v
  refine v.congr' (Eventually.of_forall fun R => ?_)
  dsimp only [normalize,Slab.shifted,offset,Five.box,LimitRank.excess,Stress.rect]
  congr 1
  ring

theorem strict_limit (h : Uniform (Stress.rect P) z (log r)) (o : 0 < r) :
    ∀ᶠ R in atTop, Strict (Five.box P R) r := by
  have a : (1:ℝ) ∈ Set.Icc (1:ℝ) 3 := by constructor <;> norm_num
  have b : (3:ℝ) ∈ Set.Icc (1:ℝ) 3 := by constructor <;> norm_num
  have g : (r:ℝ) < r + allowanceAt r := lt_add_of_pos_right _ (allowance_pos r)
  filter_upwards [(rank_limit h o a a a).eventually_lt_const g,
    (rank_limit h o a a b).eventually_lt_const g,
    (rank_limit h o a b b).eventually_lt_const g,
    (rank_limit h o b b b).eventually_lt_const g] with R i j k q
  exact ⟨i,j,k,q⟩

#print axioms excess_limit
#print axioms rank_limit
#print axioms strict_limit
end YMCS.Marked.FiniteLevel.Plateau
