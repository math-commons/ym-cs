import CylRankFixed

/-!
# Rank fees and normalized cylinder traces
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

lemma vanishes (C : ℝ) (v : 0 < μ) :
    Tendsto (fun n : ℕ => C * exp (-μ*(2*(n:ℝ)))) atTop (𝓝 0) :=
  (exp_fades v C).comp grow_two

lemma rank_z_limit (a : Cooling F₀ S.x S.y z d μ C) (v : 0 < μ)
    (k : ℕ) (q : 3 ≤ k) :
    Tendsto (fun n => Z (Stress.rect F₀) z (length (k*n)) S.x S.y) atTop (𝓝 (d:ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes C v)
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [grow_two.eventually a] with n h
  rw [Real.dist_eq]
  apply h
  have u : (↑(3*n) : ℝ) ≤ ↑(k*n) := by exact_mod_cast Nat.mul_le_mul_right n q
  unfold BoxControl.length
  push_cast at *
  linarith

lemma rank_bills (a : Cooling F₀ S.x S.y z d μ C) (v : 0 < μ) (p : 0 < d) :
    Tendsto (rankOneFee S F₀) atTop (𝓝 (d:ℝ)) ∧
    Tendsto (rankTwoFee S F₀) atTop (𝓝 (d:ℝ)) := by
  have A := rank_z_limit a v 3 (by decide)
  have B := rank_z_limit a v 6 (by decide)
  have D := rank_z_limit a v 9 (by decide)
  have u : (d:ℝ) ≠ 0 := by positivity
  have h := (A.mul A).div B u
  have j := (A.mul B).div D u
  rw [mul_div_cancel_right₀ _ u] at h j
  constructor
  · refine h.congr fun n => ?_
    rw [rankOneFee,bill_ratio _ _ (by omega) z,
      show 3*n+3*n-3*n=3*n by omega,show 3*n+3*n=6*n by omega]
    rfl
  refine j.congr fun n => ?_
  rw [rankTwoFee,bill_ratio _ _ (by omega) z,show 9*n-3*n=6*n by omega]
  rfl

lemma rank_small (a : Cooling F₀ S.x S.y z d μ C) (v : 0 < μ) (p : 0 < d) :
    ∀ᶠ n : ℕ in atTop, |rankError S F₀ n| ≤ 16*(C * exp (-μ*(2*(n:ℝ)))) := by
  filter_upwards [grow_two.eventually (a.price p v)] with n h
  rw [rankError,rankFactor,show length (3*n)=2*(n:ℝ) by unfold BoxControl.length;push_cast;ring,
    show length (3*n+3*n)=2*(n:ℝ)+n+n by unfold BoxControl.length;push_cast;ring]
  exact h _ (by positivity)

#print axioms vanishes
#print axioms rank_z_limit
#print axioms rank_bills
#print axioms rank_small

end YMCS.Marked.InfiniteBox.Cylinder
