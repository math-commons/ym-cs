import SlabRankChord

/-!
# A decaying linear combination of every family larger than the squared multiplicity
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

def atShift (l : ℕ) (W : Fin m → StateWord) (j : ℕ) (i k : Fin m) :=
  kernel l (advance (W i) j) (advance (W k) j)

lemma mid_boxes : Comparable atTop midPeriods := by
  refine ⟨fun n => 2*(n:ℝ),3,by norm_num,tendsto_natCast_atTop_atTop.const_mul_atTop two_pos,?_⟩
  exact .of_forall fun n i => by
    have h := Nat.cast_nonneg (α:=ℝ) n
    fin_cases i <;> simp [midPeriods,periods,BoxControl.length] <;> constructor <;> linarith

lemma tall_boxes : Comparable atTop (fun n => sides (rankHalf n)) := by
  have h : Tendsto rankHalf atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<3)
  exact ⟨fun n => 2*rankHalf n,1,one_pos,h.const_mul_atTop two_pos,Eventually.of_forall
    fun n i => ⟨le_rfl,by rw [one_mul];exact le_rfl⟩⟩

lemma family_infinite (s : Scalar l r) (W : Fin m → StateWord) {B : ℕ → Period}
    (c : Comparable atTop B) (j : ℕ) (i k : Fin m) :
    Tendsto (fun n => family l W (B n) j j i k) atTop (𝓝 (atShift l W j i k)) := by
  have p (a : Fin m) := (W a).upper.move_upper j (by positivity)
  have v := (limit s (pair_inj (p i) (p k)) c).const_mul (sign (W k).data)
  unfold atShift kernel gram advance
  simp only [NNReal.coe_natCast]
  exact v

theorem rank_combination (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ)
    (q : d^2 < m) (W : Fin m → StateWord) :
    ∃ b : Fin m → ℂ, ‖b‖ = 1 ∧ ∀ j : ℕ,
      timeWeight (μ/2) j * quad (atShift l W j) b ≤ quad (atShift l W 0) b := by
  have s : Scalar l d := ⟨_,_,_,_,f,p,le_rfl,v,a⟩
  obtain ⟨δ,y,c,h⟩ := rank_slack a v p q
  have w := rank_boxes f (by omega : 0 < m) y W
  unfold RankTest at w
  obtain ⟨Z,b,g,u,k⟩ := compact_coeff w
  refine ⟨b,g,?_⟩
  let J := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
  have t : J ≤ atTop := Ultrafilter.of_le _
  have e (j : ℕ) : Tendsto (fun n => wideNorm l W (μ/2) n j (Z n)) J
      (𝓝 (timeWeight (μ/2) j * quad (atShift l W j) b)) :=
    (quad_limit (A:=fun n => family l W (sides (rankHalf n)) j j) u
      (fun i k => (family_infinite s W tall_boxes j i k).mono_left t)).const_mul _
  have r := quad_limit (B:=atShift l W 0) (A:=fun n => family l W (midPeriods n) 0 0) u
    (fun i k => by simpa only [Nat.cast_zero] using (family_infinite s W mid_boxes 0 i k).mono_left t)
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

#print axioms mid_boxes
#print axioms tall_boxes
#print axioms family_infinite
#print axioms rank_combination

end YMCS.Marked.InfiniteBox
