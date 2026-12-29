import CylRankRatios

/-!
# Exponential rank slack at fixed area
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
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}

lemma weighted_small (a : Cooling F₀ S.x S.y z d μ C) (v : 0 < μ) (p : 0 < d) :
    Tendsto (rankError S F₀) atTop (𝓝 0) ∧
    Tendsto (fun n => timeWeight (μ/2) n * rankError S F₀ n) atTop (𝓝 0) := by
  have h (t : ℝ) (u : 0 < t) := (vanishes C u).const_mul 16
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
  rw [mul_left_comm,mul_left_comm (exp _) C,← exp_add]
  congr 3
  ring

def roomRank (S : Base) (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  reserve m δ (rankOneFee S F₀ n) (rankError S F₀ n)

def leakRank (S : Base) (m : ℕ) (δ : ℝ) (F₀ : Period → ℝ) (n : ℕ) :=
  chargeRank m δ (rankOneFee S F₀ n) (rankTwoFee S F₀ n) (rankError S F₀ n)

lemma rank_slack (a : Cooling F₀ S.x S.y z d μ C) (v : 0 < μ) (p : 0 < d)
    (q : d^2 < m) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ n in atTop, δ/4 < roomRank S m δ F₀ n) ∧
      Tendsto (fun n => timeWeight (μ/2) n * leakRank S m δ F₀ n) atTop (𝓝 0) := by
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

end YMCS.Marked.InfiniteBox.Cylinder
