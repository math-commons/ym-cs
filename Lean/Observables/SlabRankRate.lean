import SlabRankRatios

/-!
# Strict dimension slack for more than d squared vectors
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
variable {F₀ : Period → ℝ} {z δ : ℝ}

lemma weighted_small (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d) :
    Tendsto (rankError F₀) atTop (𝓝 0) ∧
    Tendsto (fun n => timeWeight (μ/2) n * rankError F₀ n) atTop (𝓝 0) := by
  have h (t : ℝ) (u : 0 < t) := (vanishes d u).const_mul 16
  simp only [mul_zero] at h
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h μ v) (.of_forall fun _ => abs_nonneg _) (rank_small a v p)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h (μ/2) (by positivity)) (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [rank_small a v p] with n y
  rw [Function.comp_apply,abs_mul,timeWeight,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left y (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_left_comm (exp _) (pref d),← exp_add]
  congr 3
  ring

def roomRank (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  reserve m δ (rankOneFee F₀ n) (rankError F₀ n)

def leakRank (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  chargeRank m δ (rankOneFee F₀ n) (rankTwoFee F₀ n) (rankError F₀ n)

lemma rank_slack (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) (p : 0 < d)
    (q : d^2 < m) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ n in atTop, δ/4 < roomRank m δ F₀ n) ∧
      Tendsto (fun n => timeWeight (μ/2) n * leakRank m δ F₀ n) atTop (𝓝 0) := by
  let u := (d:ℝ)^2
  have y : 0 < u := by unfold u;positivity
  let δ := 1/(2*u)
  have g : 0 < δ := by unfold δ;positivity
  have b : u+1 ≤ (m:ℝ) := by unfold u;exact_mod_cast q
  have j : δ*(m-(1+δ)*((d:ℝ)*(1+0))^2) > δ/4 := by
    have e : δ*u=1/2 := by unfold δ;field_simp
    simp only [add_zero,mul_one]
    change δ*(m-(1+δ)*u)>δ/4
    nlinarith [mul_le_mul_of_nonneg_left b g.le,congrArg (δ * ·) e]
  obtain ⟨h,k⟩ := rank_bills a v p
  obtain ⟨i,r⟩ := weighted_small a v p
  have o := (((tendsto_const_nhds (x:=(m:ℝ))).sub
    (((h.mul (i.const_add 1)).pow 2).const_mul (1+δ))).const_mul δ)
  refine ⟨δ,g,o.eventually (lt_mem_nhds j),?_⟩
  have t := (((h.mul k).const_mul ((m:ℝ)*(1+δ)*2)).mul ((i.const_add 2).mul r))
  rw [mul_zero,mul_zero] at t
  refine t.congr fun n => ?_
  unfold leakRank chargeRank
  ring

#print axioms weighted_small
#print axioms rank_slack

end YMCS.Marked.InfiniteBox
