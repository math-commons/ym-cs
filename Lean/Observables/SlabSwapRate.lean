import SlabSwapLimit

/-!
# Keeping the full exponential rate in physical units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Five.Exterior.LimitRank (pref Fast pref_pos)
variable {F₀ : Period → ℝ} {z ε : ℝ}

def large (n : ℕ) := 9*n+3

def lateCost (F₀ : Period → ℝ) (n : ℕ) := chargeCost F₀ (large n) (3*n) (3*n+3)

lemma late_bound (F₀ : Period → ℝ) (z : ℝ) (p : 0 < r) (g : 0 < n)
    (q : ε ≤ (r:ℝ)/2)
    (h : ∀ t ∈ Set.Icc (2*(n:ℝ)) (8*(n:ℝ)),
      |LimitRank.Z (Stress.rect F₀) z t (length (large n)) (length (large n)) - r| ≤ ε) :
    lateCost F₀ n ≤ 4*(3*(r:ℝ))^2*(3*(r:ℝ))^2*(16*ε) := by
  have w : (1:ℝ) ≤ n := by exact_mod_cast g
  have k : (1:ℝ) ≤ r := by exact_mod_cast p
  have y (i : ℕ) (a : 3*n ≤ i) (b : i ≤ large n) : length i ∈ Set.Icc (2*(n:ℝ)) (8*(n:ℝ)) := by
    have t : 3*(n:ℝ) ≤ i := by exact_mod_cast a
    have u : (i:ℝ) ≤ 9*(n:ℝ)+3 := by exact_mod_cast b
    unfold BoxControl.length
    constructor <;> linarith
  have u := y (3*n) le_rfl (by unfold large;omega)
  have v := y (3*n+3) (by omega) (by unfold large;omega)
  have x : (length (3*n)+length (3*n+3))/2 ∈ Set.Icc (2*(n:ℝ)) (8*(n:ℝ)) :=
    ⟨by linarith [u.1,v.1],by linarith [u.2,v.2]⟩
  have f (i j) (a : 3*n ≤ i) (b : i+3*n ≤ j) (c : j ≤ large n) :
      bill F₀ (large n) (large n) i j ≤ (3*(r:ℝ))^2 := by
    rw [bill_ratio _ _ _ (by omega) z]
    exact (ratio_bound k q (h _ (y i a (by omega))) (h _ (y _ (by omega) (by omega)))
      (h _ (y j (by omega) c))).le
  unfold lateCost chargeCost
  rw [BoxControl.ratio_identity F₀ _ _ _ _ z]
  have a := f (3*n) (3*n+3*n) le_rfl le_rfl (by unfold large;omega)
  have b := f (3*n+3) (large n) (by omega) (by unfold large;omega) le_rfl
  have o (i j) : 0 ≤ bill F₀ (large n) (large n) i j := (exp_pos _).le
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) b (o _ _)
    (by positivity)) (BoxControl.ratio k q (h _ u) (h _ v) (h _ x)) (abs_nonneg _) (by positivity)

def timeWeight (μ : ℝ) (n : ℕ) := exp (2*(n:ℝ)*μ)

theorem late_uniform (f : Fast (Stress.rect F₀) z r (pref r) μ) (p : 0 < r) (v : 0 < μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, timeWeight μ n * lateCost F₀ n ≤ B := by
  have y : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -2*μ < 0))).const_mul (pref r)
  rw [mul_zero] at t
  have h : Tendsto (fun n : ℕ => pref r * exp (-μ*(2*(n:ℝ)))) atTop (𝓝 0) :=
    t.congr fun n => by rw [← exp_nat_mul];congr 2;ring
  have w := pref_pos r
  refine ⟨4*(3*(r:ℝ))^2*(3*(r:ℝ))^2*(16*pref r),by positivity,?_⟩
  filter_upwards [y.eventually (f 4),h.eventually (gt_mem_nhds
    (by positivity : 0 < (r:ℝ)/2)),eventually_gt_atTop 0] with n a b g
  have u : (1:ℝ) ≤ n := by exact_mod_cast g
  have m : length (large n) ∈ Set.Icc (2*(n:ℝ)) (4*(2*(n:ℝ))) := by
    unfold large BoxControl.length;push_cast;constructor <;> linarith
  have j := late_bound F₀ z p g b.le (fun s d =>
    a _ ⟨d.1,by linarith [d.2]⟩ _ m _ m)
  refine (mul_le_mul_of_nonneg_left j (show 0 ≤ timeWeight μ n from (exp_pos _).le)).trans_eq ?_
  rw [timeWeight,show -μ*(2*(n:ℝ)) = -(2*n*μ) by ring,exp_neg]
  field_simp

#print axioms late_bound
#print axioms late_uniform

end YMCS.Marked.InfiniteBox
