import CrossRatio

/-!
# Finite control of eight-point growth by two-point readings

Assume only the within-spacing cube comparisons. From any unbounded
list of time indices at each fixed pair of spatial indices, finitely
many triples suffice. The sum of pair magnitudes enters to the fourth
power. This theorem does not require any bound on the pairs.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {δ : ℝ} {k : ℤ} {q : ℕ} {v : ℕ → ℝ}

def Available (A : ℕ → ℕ → ℕ → Prop) :=
  ∀ i j : ℕ, 0 < i → 0 < j → ∃ᶠ q in atTop, A i j q

def ChoiceBox (A : ℕ → ℕ → ℕ → Prop) (m : ℕ) (o : Mesh 1) :=
  ∃ i j l : ℕ, 0 < i ∧ 0 < j ∧ 0 < l ∧ i ≤ m ∧ j ≤ m ∧ l ≤ m ∧ A i j l ∧ PairBox l o ∧
    (o.sides 0).val = sideIndex i o.a ∧ (o.sides 1).val = sideIndex j o.a

def FiniteControl (k : ℤ) (A : ℕ → ℕ → ℕ → Prop) (q m : ℕ) (a : ℝ) :=
  cubeSize k (1/(q:ℝ)) a ≤ (m:ℝ)^4 ∨
  ∃ o : Mesh 1, o.a = a ∧ ChoiceBox A m o ∧
    cubeSize k (1/(q:ℝ)) a ≤ ((m:ℝ) * pairTotal k o)^4

variable {A : ℕ → ℕ → ℕ → Prop}

lemma no_finite_sequence (a : ¬ ∃ m : ℕ, ∀ᶠ t in schedule δ, FiniteControl k A q m t) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (schedule δ) ∧ (∀ i, (meshFor (v i)).a = v i) ∧
      ∀ i, ¬ FiniteControl k A q (i+1) (v i) := by
  have e (m : ℕ) : ∃ t, (∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, t = midSpacing δ M j) ∧
      (meshFor t).a = t ∧ t < 1/((m:ℝ)+1) ∧ ¬FiniteControl k A q (m+1) t := by
    have u : ∃ᶠ t in schedule δ, ¬FiniteControl k A q (m+1) t := by
      intro y
      exact a ⟨m+1,y.mono fun t h => not_not.mp h⟩
    have s : ∀ᶠ t in schedule δ, ∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, t = midSpacing δ M j :=
      (show _ from (eventually_mem_set.mpr (mem_principal_self _))).filter_mono inf_le_right
    have r : Tendsto (fun t : ℝ => t) (schedule δ) (𝓝 0) :=
      (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left).trans nhdsWithin_le_nhds
    obtain ⟨t,x,y,g,l⟩ := (u.and_eventually (s.and ((seed_spacing.filter_mono inf_le_left).and
      (r.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(m+1))))))).exists
    exact ⟨t,y,g,l,x⟩
  choose v g using e
  have p (i : ℕ) : 0 < v i := (g i).2.1 ▸ (meshFor (v i)).pos
  have d : Tendsto v atTop (𝓝 0) := squeeze_zero (fun i => (p i).le) (fun i => (g i).2.2.1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨v,tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨d,Eventually.of_forall p⟩,
    tendsto_principal.mpr (Eventually.of_forall fun i => (g i).1)⟩,
    fun i => (g i).2.1,fun i => (g i).2.2.2⟩

lemma size_escapes (b : ∀ i, ¬ FiniteControl k A q (i+1) (v i)) :
    Tendsto (fun i => cubeSize k (1/(q:ℝ)) (v i)) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  have y := lt_of_not_ge (fun h => b i (Or.inl h))
  exact (show (i:ℝ) ≤ ((i+1:ℕ):ℝ) by simp).trans
    ((le_self_pow₀ (by simp : (1:ℝ) ≤ ((i+1:ℕ):ℝ)) (by decide : 4 ≠ 0)).trans y.le)

lemma pair_scaled {o : Mesh 1} (k : ℤ) (p : Label) {x : ℝ} (g : 0 < x) {i : ℕ}
    (b : (((i+1:ℕ):ℝ)*pairTotal k o)^4 ≤ x) :
    ‖(inverseRoot x:ℂ)^2 * pairValue k p o‖ ≤ 1/((i:ℝ)+1) := by
  have y := mul_le_mul_of_nonneg_left b (show 0 ≤ |inverseRoot x|^8 by positivity)
  rw [root_eight g,inv_mul_cancel₀ g.ne'] at y
  have m : |inverseRoot x|^2 * (((i+1:ℕ):ℝ)*pairTotal k o) ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [mul_pow,← pow_mul,one_pow,root_eight g]
    exact y
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  rw [Nat.cast_add,Nat.cast_one,mul_comm ((i:ℝ)+1),← mul_assoc] at m
  have d : ‖pairValue k p o‖ ≤ pairTotal k o :=
    single_le_sum (f:=fun l => ‖pairValue k l o‖) (fun _ _ => norm_nonneg _) (mem_univ p)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity)).trans m


lemma failed_widths (u : Available A) (b : ∀ i, ¬ FiniteControl k A q (i+1) (v i)) :
    Widths k atTop v (fun i => inverseRoot (cubeSize k (1/(q:ℝ)) (v i))) := by
  intro w l g L h f
  obtain ⟨i,d,c⟩ := l 0
  obtain ⟨j,e,z⟩ := l 1
  refine ((u i j d e).and_eventually ((band_widths h).and
    (eventually_gt_atTop (0:ℕ)))).mono fun m y r p => ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_box h r (y.2.1 r) f,eventually_ge_atTop i,eventually_ge_atTop j,
    eventually_ge_atTop m] with s B a₁ a₂ a₃
  let o := auxiliary h r (w s)
  have k₁ : (o.sides 0).val = sideIndex i o.a :=
    (congrArg Subtype.val (full_width (w s) (1/(m:ℝ)) (by decide : (0:Axis) ≠ 2))).trans (c s)
  have k₂ : (o.sides 1).val = sideIndex j o.a :=
    (congrArg Subtype.val (full_width (w s) (1/(m:ℝ)) (by decide : (1:Axis) ≠ 2))).trans (z s)
  have a : ChoiceBox A (s+1) o := ⟨i,j,m,d,e,y.2.2,by omega,by omega,by omega,y.1,B,k₁,k₂⟩
  apply pair_scaled k p (zero_lt_one.trans_le (cubeSize_one ..))
  exact le_of_not_gt (fun t => b s (Or.inr ⟨o,g s,a,t.le⟩))

theorem finite_control (u : Available A) (a : RelativeCubes k δ (1/(q:ℝ))) (m : 0 < q) :
    ∃ M : ℕ, ∀ᶠ t in schedule δ, FiniteControl k A q M t := by
  by_contra c
  obtain ⟨v,t,g,b⟩ := no_finite_sequence c
  let R := fun i => inverseRoot (cubeSize k (1/(q:ℝ)) (v i))
  have e (p : Label) : Tendsto (fun i => |R i|^8 * ‖test k p (smallCube (1/(q:ℝ)) (v i))‖)
      atTop (𝓝 0) := by
    refine cube_of_words (by positivity) p ?_ (t.mono_right inf_le_left)
    intro n X d h x z
    have s : Thin X n 2 := fun U _ => by simpa only [Fintype.card_fin] using card_le_univ U
    exact listed_null (a.budget t) (failed_widths u b) n 2 p d s h (reference_listed m g)
      (fun i => g i) z
  have y := ((root_limit (size_escapes b)).abs.pow 8).add (e (Cyclic.diag 0)) |>.add (e mixed01)
  simp only [abs_zero,zero_pow (show (8:ℕ) ≠ 0 by decide),zero_add] at y
  have z : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    refine y.congr fun i => ?_
    change |R i|^8 + |R i|^8 * _ + |R i|^8 * _ = _
    have d : |R i|^8 * cubeSize k (1/(q:ℝ)) (v i) = 1 := by
      have p := zero_lt_one.trans_le (cubeSize_one k (1/(q:ℝ)) (v i))
      rw [show |R i|^8 = _ from root_eight p,inv_mul_cancel₀ p.ne']
    simpa only [cubeSize,mul_add,mul_one] using d
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds z)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
