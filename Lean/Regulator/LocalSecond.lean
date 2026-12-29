import ExponentialRoot
import QuadraticFrames

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {I E Y : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y]

variable {P : I → Y} {L : ℝ} {A : Vec I E →ₗ[ℝ] Vec I E}

def Apart (P : I → Y) (L : ℝ) (x y : Vec I E) :=
  ∀ i j, dist (P i) (P j) ≤ L → x i = 0 ∨ y j = 0

def NoCross (P : I → Y) (L : ℝ) (F : Vec I E → ℝ) :=
  ∀ x y, Apart P L x y → F (x+y) + F 0 = F x + F y

def Local (P : I → Y) (z : Y) (d : ℝ) (F : Vec I E → ℝ) :=
  ∀ x y, (∀ i, dist (P i) z ≤ d → x i = y i) → F x = F y

variable {F G : Vec I E → ℝ} {z : Y} {d : ℝ}

omit [InnerProductSpace ℝ E] in
lemma split (h : Local P z d F) (k : d+d ≤ L) : NoCross P L F := by
  intro x y a
  by_cases b : ∀ i, dist (P i) z ≤ d → x i = 0
  · rw [h (x+y) y (by intro i e; rw [PiLp.add_apply,b i e,zero_add]),h x 0 b,add_comm]
  · push Not at b
    obtain ⟨i,hi,u⟩ := b
    have g (j) (e : dist (P j) z ≤ d) : y j = 0 := by
      rw [dist_comm] at e
      exact (a i j ((dist_triangle _ z _).trans ((add_le_add hi e).trans k))).resolve_left u
    rw [h (x+y) x (by intro j e; rw [PiLp.add_apply,g j e,add_zero]),h y 0 g]

omit [Fintype I] [InnerProductSpace ℝ E] in
lemma total {J : Type*} [Fintype J] {f : J → Vec I E → ℝ}
    (h : ∀ j, NoCross P L (f j)) : NoCross P L (fun x => ∑ j, f j x) := by
  intro x y a
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => h j x y a

omit [Fintype I] [InnerProductSpace ℝ E] in
lemma combine (h : NoCross P L F) (k : NoCross P L G) (a b : ℝ) :
    NoCross P L (fun x => a * F x + G x / b) := by
  intro x y e
  simp only [div_eq_mul_inv]
  linear_combination a * (h x y e) + b⁻¹ * (k x y e)

lemma cross (h : A.IsSymmetric) (f : Second F A) (u : NoCross P L F)
    {x y : Vec I E} (e : Apart P L x y) : inner ℝ (A x) y = 0 := by
  have t (c : ℝ) : Apart P L (c • x) (c • y) := by
    intro i j d
    rcases e i j d with g | g
    · left; rw [PiLp.smul_apply,g,smul_zero]
    · right; rw [PiLp.smul_apply,g,smul_zero]
  have p := tendsto_nhds_unique (f (x+y))
    (((f x).add (f y)).congr' (Eventually.of_forall (fun c => by
      simp only [smul_add]
      have a := u _ _ (t c)
      simp only [div_eq_mul_inv]
      linear_combination -(2*(c^2)⁻¹) * a)))
  rw [HighForm.expand h] at p
  linarith

theorem reach (h : A.IsSymmetric) (f : Second F A) (u : NoCross P L F) : Reach P A L := by
  intro x i e
  have a : Apart P L x (PiLp.single 2 i ((A x) i)) := by
    intro j k d
    by_cases t : k = i
    · subst k
      left
      exact e j (by rwa [dist_comm])
    · right; rw [PiLp.single_apply,if_neg t]
  have p := cross h f u a
  rw [PiLp.inner_apply,sum_eq_single i] at p
  · rw [PiLp.single_eq_same,real_inner_self_eq_norm_sq] at p
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp p)
  · intro j _ t
    rw [PiLp.single_apply,if_neg t,inner_zero_right]
  · simp

end YMCS.HighForm.Series
end
