import CylRankChord

/-!
# An exponentially decaying linear combination in each large family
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

def atShift (l : ℕ) (W : Fin m → Word S) (j : ℕ) (i k : Fin m) :=
  kernel l (advance (W i) j) (advance (W k) j)

lemma family_infinite (l : ℕ) (W : Fin m → Word S) {B : ℕ → ℝ}
    (c : Tendsto B atTop atTop) (j : ℕ) (i k : Fin m) :
    Tendsto (fun n => family l (words W) (S.period (B n)) j j i k) atTop
      (𝓝 (atShift l W j i k)) := by
  have p (a : Fin m) := (W a).upper.later (u:=j) (by positivity)
  have v := ((tends l S.px S.py ((p i).pair (p k))).comp
    (c.const_mul_atTop two_pos)).const_mul (sign (W k).data)
  unfold atShift kernel gram advance
  simp only [NNReal.coe_natCast]
  exact v

theorem rank_combination (f : Replicas.Profile l F₀)
    (a : Cooling F₀ S.x S.y z d μ C) (p : 0 < d) (v : 0 < μ)
    (q : d^2 < m) (W : Fin m → Word S) :
    ∃ b : Fin m → ℂ, ‖b‖ = 1 ∧ ∀ j : ℕ,
      timeWeight (μ/2) j * quad (atShift l W j) b ≤ quad (atShift l W 0) b := by
  have tall : Tendsto rankHalf atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<3)
  obtain ⟨δ,y,c,h⟩ := rank_slack a v p q
  have w := rank_boxes f (by omega : 0 < m) y W
  unfold RankTest at w
  obtain ⟨Z,b,g,u,k⟩ := compact_coeff w
  refine ⟨b,g,?_⟩
  let J := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
  have t : J ≤ atTop := Ultrafilter.of_le _
  have e (j : ℕ) : Tendsto (fun n => wideNorm l W (μ/2) n j (Z n)) J
      (𝓝 (timeWeight (μ/2) j * quad (atShift l W j) b)) :=
    (quad_limit (A:=fun n => family l (words W) (S.period (rankHalf n)) j j) u
      (fun i k => (family_infinite l W tall j i k).mono_left t)).const_mul _
  have r := quad_limit (B:=atShift l W 0) (A:=fun n : ℕ => family l (words W) (S.period n) 0 0) u
    (fun i k => by simpa only [Nat.cast_zero] using (family_infinite l W tendsto_natCast_atTop_atTop 0 i k).mono_left t)
  have r₁ := (h.mono_left t).mul r
  rw [zero_mul] at r₁
  have i : ∀ᶠ n in J, wideNorm l W (μ/2) n n (Z n) ≤ 1 := by
    filter_upwards [k.filter_mono t,c.filter_mono t,
      r₁.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))] with n m₁ v₁ x
    apply le_of_mul_le_mul_left _ ((by positivity : 0 < δ/4).trans v₁)
    rw [mul_one,wideNorm,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left m₁ (show 0 ≤ timeWeight (μ/2) n from (exp_pos _).le)).trans ?_
    rw [← mul_assoc]
    exact x.le.trans v₁.le
  have o := interpolate_filter t e ((rank_midpoints l (μ/2) W Z).filter_mono t) i
  simpa only [timeWeight,Nat.cast_zero,mul_zero,zero_mul,exp_zero,one_mul] using o

#print axioms family_infinite
#print axioms rank_combination

end YMCS.Marked.InfiniteBox.Cylinder
