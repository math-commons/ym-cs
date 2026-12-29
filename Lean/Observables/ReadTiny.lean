import ReadStrict

/-!
# The thermal deficit passes a vanishing strict threshold at large size
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

def threshold (d : ℕ) (μ : ℝ) (n : ℕ) := 32*pref d * exp (-μ*unitSize n)

lemma threshold_pos (d : ℕ) (μ : ℝ) (n : ℕ) : 0 < threshold d μ n :=
  mul_pos (mul_pos (by norm_num) (pref_pos d)) (exp_pos _)

lemma threshold_limit (d : ℕ) (u : 0 < μ) :
    Tendsto (threshold d μ) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (show -(μ/3) < 0 by linarith))).const_mul (32*pref d)
  rw [mul_zero] at h
  exact h.congr fun n => by rw [threshold,← exp_nat_mul,unitSize];congr 2; ring

lemma adjusted (F : Box) (p : 0 < d) (t z : ℝ) :
    defect (reduced F d) t = 1 -
      d * LimitRank.Z F z (2*t) (2*t) (2*t) / LimitRank.Z F z t (2*t) (2*t) ^ 2 := by
  rw [reduced_defect _ p,defect,Exterior.loss,miss,sub_sub_cancel,
    LimitRank.Z,LimitRank.Z,LimitRank.excess,LimitRank.excess,sq,← exp_add,
    mul_div_assoc,← exp_sub]
  congr 3
  ring

lemma strict_small (p : 0 < d) (u : 0 < μ) (a : Fast (Stress.rect Z₀) z d (pref d) μ) :
    ∀ᶠ n in atTop, defect (reduced (Stress.rect Z₀) d) (unitSize n) < threshold d μ n := by
  have v : Tendsto unitSize atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)
  have g : (0:ℝ) < d := by exact_mod_cast p
  filter_upwards [v.eventually (a 2),eventually_gt_atTop 0,
    (threshold_limit d u).eventually (gt_mem_nhds g)] with n w k h
  have j : 0 < unitSize n := by unfold unitSize; positivity
  have i : unitSize n ∈ Set.Icc (unitSize n) (2*unitSize n) := ⟨le_rfl,by linarith only [j]⟩
  have b : 2*unitSize n ∈ Set.Icc (unitSize n) (2*unitSize n) := ⟨i.2,le_rfl⟩
  have t := w _ i _ b _ b
  have r := w _ b _ b _ b
  have m := threshold_pos d μ n
  change threshold d μ n < d at h
  unfold threshold at h m ⊢
  have f := BoxControl.ratio (show (1:ℝ) ≤ d by exact_mod_cast p)
    (by linarith only [h,g] : pref d * exp (-μ*unitSize n) ≤ d/2)
    (show |(d:ℝ)-d| ≤ _ by rw [sub_self,abs_zero];linarith only [m]) r t
  rw [adjusted _ p _ z]
  linarith only [m,(abs_le.mp f).1]

#print axioms threshold_pos
#print axioms threshold_limit
#print axioms adjusted
#print axioms strict_small

end YMCS.Marked.InfiniteBox.FiniteRead
