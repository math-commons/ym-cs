import CylinderSwapLimit

/-!
# Exponential control of the time-swap charge under fixed-space cooling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

variable {ε : ℝ}

def lateCost (S : Base) (F₀ : Period → ℝ) (n : ℕ) :=
  charge S F₀ (large n) (3*n) (3*n+3)

lemma bill_ratio (P : Period → ℝ) (S : Base) (v : c ≤ d) (ρ : ℝ) :
    bill S P c d =
      LimitRank.Z (Stress.rect P) ρ (length c) S.x S.y *
      LimitRank.Z (Stress.rect P) ρ (length (d-c)) S.x S.y /
      LimitRank.Z (Stress.rect P) ρ (length d) S.x S.y := by
  rw [bill,LimitRank.Z,LimitRank.Z,LimitRank.Z,← exp_add,← exp_sub]
  simp only [LimitRank.excess]
  congr 1
  have h : length (d-c) = length d - length c := by
    unfold BoxControl.length
    rw [Nat.cast_sub v]
    ring
  rw [h]
  ring

lemma late_bound (S : Base) (F₀ : Period → ℝ) (z : ℝ) (p : 0 < r) (g : 0 < n)
    (q : ε ≤ (r:ℝ)/2)
    (h : ∀ t ∈ Set.Icc (2*(n:ℝ)) (8*(n:ℝ)),
      |LimitRank.Z (Stress.rect F₀) z t S.x S.y - r| ≤ ε) :
    lateCost S F₀ n ≤ 4*(3*(r:ℝ))^2*(3*(r:ℝ))^2*(16*ε) := by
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
      bill S F₀ i j ≤ (3*(r:ℝ))^2 := by
    rw [bill_ratio _ _ (by omega) z]
    exact (ratio_bound k q (h _ (y i a (by omega))) (h _ (y _ (by omega) (by omega)))
      (h _ (y j (by omega) c))).le
  unfold lateCost charge
  rw [BoxControl.ratio_identity F₀ _ _ _ _ z]
  have a := f (3*n) (3*n+3*n) le_rfl le_rfl (by unfold large;omega)
  have b := f (3*n+3) (large n) (by omega) (by unfold large;omega) le_rfl
  have o (i j) : 0 ≤ bill S F₀ i j := (exp_pos _).le
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) b (o _ _)
    (by positivity)) (BoxControl.ratio k q (h _ u) (h _ v) (h _ x)) (abs_nonneg _) (by positivity)

theorem Cooling.late (h : Cooling Z₀ S.x S.y z d μ C) (p : 0 < d) (v : 0 < μ) (b : 0 < C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, timeWeight μ n * lateCost S Z₀ n ≤ B := by
  have y : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  refine ⟨4*(3*(d:ℝ))^2*(3*(d:ℝ))^2*(16*C),by positivity,?_⟩
  filter_upwards [y.eventually (h.control p v),eventually_gt_atTop 0] with n a g
  have k := late_bound S Z₀ z p g a.1 (fun t e => a.2 t e.1)
  refine (mul_le_mul_of_nonneg_left k (show 0 ≤ timeWeight μ n from (exp_pos _).le)).trans_eq ?_
  rw [timeWeight,show -μ*(2*(n:ℝ)) = -(2*n*μ) by ring,exp_neg]
  field_simp

#print axioms bill_ratio
#print axioms late_bound
#print axioms Cooling.late

end YMCS.Marked.InfiniteBox.Cylinder
