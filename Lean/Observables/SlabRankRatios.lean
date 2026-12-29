import SlabRankFixed

/-!
# The two costs tend to the thermal multiplicity and the error decays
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

open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}

def normalizedBox (F₀ : Period → ℝ) (z : ℝ) (n : ℕ) (t : ℝ) :=
  LimitRank.Z (Stress.rect F₀) z t (length (9*n)) (length (9*n))

lemma thermal_window (a : Fast (Stress.rect F₀) z d (pref d) μ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (2*(n:ℝ)) (6*(n:ℝ)),
      |normalizedBox F₀ z n t - d| ≤ pref d * exp (-μ*(2*(n:ℝ))) := by
  have y : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [y.eventually (a 3)] with n b
  have w := Nat.cast_nonneg (α:=ℝ) n
  have h : length (9*n) ∈ Set.Icc (2*(n:ℝ)) (3*(2*(n:ℝ))) := by
    unfold BoxControl.length;push_cast;constructor <;> linarith
  exact fun t u => b t ⟨u.1,by linarith [u.2]⟩ _ h _ h

lemma vanishes (d : ℕ) (v : 0 < μ) :
    Tendsto (fun n : ℕ => pref d * exp (-μ*(2*(n:ℝ)))) atTop (𝓝 0) := by
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -2*μ < 0))).const_mul (pref d)
  rw [mul_zero] at y
  exact y.congr fun n => by rw [← exp_nat_mul];congr 2;ring

lemma rank_z_limit (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ)
    (k : ℕ) (q : 3 ≤ k) (g : k ≤ 9) :
    Tendsto (fun n => normalizedBox F₀ z n (length (k*n))) atTop (𝓝 (d:ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes d v)
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [thermal_window a] with n h
  rw [Real.dist_eq]
  apply h
  have u : (↑(3*n) : ℝ) ≤ ↑(k*n) := by exact_mod_cast Nat.mul_le_mul_right n q
  have y : (↑(k*n) : ℝ) ≤ ↑(9*n) := by exact_mod_cast Nat.mul_le_mul_right n g
  unfold BoxControl.length
  push_cast at *
  constructor <;> linarith

lemma rank_bills (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    Tendsto (rankOneFee F₀) atTop (𝓝 (d:ℝ)) ∧
    Tendsto (rankTwoFee F₀) atTop (𝓝 (d:ℝ)) := by
  have A := rank_z_limit a v 3 (by decide) (by decide)
  have B := rank_z_limit a v 6 (by decide) (by decide)
  have D := rank_z_limit a v 9 (by decide) (by decide)
  have u : (d:ℝ) ≠ 0 := by positivity
  have h := (A.mul A).div B u
  have j := (A.mul B).div D u
  rw [mul_div_cancel_right₀ _ u] at h j
  constructor
  · refine h.congr fun n => ?_
    rw [rankOneFee,bill_ratio _ _ _ (by omega) z,
      show 3*n+3*n-3*n=3*n by omega,show 3*n+3*n=6*n by omega]
    rfl
  refine j.congr fun n => ?_
  rw [rankTwoFee,bill_ratio _ _ _ (by omega) z,show 9*n-3*n=6*n by omega]
  rfl

lemma rank_small (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    ∀ᶠ n : ℕ in atTop, |rankError F₀ n| ≤ 16*(pref d * exp (-μ*(2*(n:ℝ)))) := by
  filter_upwards [thermal_window a,(vanishes d v).eventually
    (gt_mem_nhds (by positivity : 0 < (d:ℝ)/2))] with n h q
  have w := Nat.cast_nonneg (α:=ℝ) n
  rw [rankError,rankFactor,BoxControl.ratio_identity _ _ _ _ _ z]
  apply BoxControl.ratio (by exact_mod_cast p : (1:ℝ) ≤ d) q.le
  all_goals apply h; unfold BoxControl.length;push_cast;constructor <;> linarith

#print axioms thermal_window
#print axioms vanishes
#print axioms rank_z_limit
#print axioms rank_bills
#print axioms rank_small

end YMCS.Marked.InfiniteBox
