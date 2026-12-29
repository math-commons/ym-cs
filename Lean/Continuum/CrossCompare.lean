import CrossTransfer

/-!
# The reverse estimate and a finite envelope

Under the comparisons between cubes, the reference reading also
controls every pair in each fixed band. The resulting inequalities
compare the reference with a maximum over a fixed finite list.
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


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {δ ρ : ℝ} {k : ℤ} {q M : ℕ} {A : ℕ → ℕ → ℕ → Prop}

def normalizedTotal (k : ℤ) (ρ : ℝ) (o : Mesh 1) :=
  |inverseRoot (cubeSize k ρ o.a)|^2 * pairTotal k o

lemma relative_pairs (a : RelativeCubes k δ ρ) (h : L ∈ sizes) (r : 0 < 1/(q:ℝ))
    (v : Tendsto (fun s => (w s).a) H (schedule δ))
    (t : Tendsto w H (approach thermalNode L)) (d : ∀ i, PairBox q (w i)) :
    ∃ C : ℝ, ∀ᶠ i in H, normalizedTotal k ρ (w i) ≤ C := by
  let X := singlePoint L
  have j : X ∈ separated 1 := one_clear h
  let x := Marks.model w X
  have g : x.Approaches H X := Marks.model_limit j.1 t
  have l := nudge_limit j.1 g (middle_tiny r g 0)
  let R := fun i => inverseRoot (cubeSize k ρ (w i).a)
  have y (p : Label) : ∃ C : ℝ, ∀ᶠ i in H, |R i|^2 * ‖pairValue k p (w i)‖ ≤ C := by
    obtain ⟨C,c⟩ := amplitude_cap (a.budget v) (p:=p)
      trivial j r (singleton_slice X 0) (fun _ => rfl) l
    refine ⟨C^2,?_⟩
    filter_upwards [c] with i e
    rw [diameter_eq] at e
    rw [pair_unchanged k p h r (d i),pairValue,← diameter_norm,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) e 2
  choose C c using y
  refine ⟨∑ p, C p,?_⟩
  filter_upwards [eventually_all.mpr c] with i z
  rw [normalizedTotal,pairTotal,mul_sum]
  exact sum_le_sum fun p _ => z p

theorem relative_band (a : RelativeCubes k δ ρ) (m : 0 < q) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, ∀ o : Mesh 1, o.a = t → PairBox q o →
      normalizedTotal k ρ o ≤ C := by
  by_contra c
  let T := {a | ∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, a = midSpacing δ M j}
  have b (i : ℕ) : ∃ o : Mesh 1, o.a ≤ 1/((i:ℝ)+1) ∧ o.a ∈ T ∧ PairBox q o ∧
      (i:ℝ) < normalizedTotal k ρ o := by
    have e : ∃ᶠ t in schedule δ, ∃ o : Mesh 1, o.a = t ∧ PairBox q o ∧
        (i:ℝ) < normalizedTotal k ρ o := by
      intro z
      exact c ⟨i,z.mono fun t y o g f => le_of_not_gt (fun u => y ⟨o,g,f,u⟩)⟩
    have s : ∀ᶠ t in schedule δ, t ∈ T :=
      (eventually_mem_set.mpr (mem_principal_self T)).filter_mono inf_le_right
    have v : Tendsto (fun t : ℝ => t) (schedule δ) (𝓝 0) :=
      (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left).trans nhdsWithin_le_nhds
    obtain ⟨t,⟨o,rfl,f,l⟩,g,y⟩ := (e.and_eventually
      (s.and (v.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(i+1)))))).exists
    exact ⟨o,y.le,g,f,l⟩
  choose w g using b
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have v : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have d : Tendsto (fun i => (w i).a) atTop (𝓝 0) :=
    squeeze_zero (fun i => (w i).pos.le) (fun i => (g i).1) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨L,h,t⟩ := band_limit m (U:=U) (w:=w) (d.mono_left v) (fun i => (g i).2.2.1.1)
  have z : Tendsto (fun i => (w i).a) atTop (schedule δ) :=
    tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨d,Eventually.of_forall fun i => (w i).pos⟩,
      tendsto_principal.mpr (Eventually.of_forall fun i => (g i).2.1)⟩
  obtain ⟨C,s⟩ := relative_pairs a h (by positivity : 0 < 1/(q:ℝ)) (z.mono_left v) t
    (fun i => (g i).2.2.1)
  obtain ⟨i,u,y⟩ := (s.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop C)).filter_mono v)).exists
  exact (lt_irrefl C) ((y.trans (g i).2.2.2).trans_le u)


lemma normalized_fourth (k : ℤ) (ρ : ℝ) (o : Mesh 1) :
    (normalizedTotal k ρ o)^4 * cubeSize k ρ o.a = (pairTotal k o)^4 := by
  have p := zero_lt_one.trans_le (cubeSize_one k ρ o.a)
  rw [normalizedTotal,mul_pow,← pow_mul,root_eight p,mul_right_comm,inv_mul_cancel₀ p.ne',one_mul]

lemma reverse_pair (k : ℤ) (ρ : ℝ) {o : Mesh 1} (g : (meshFor o.a).a = o.a) (b : PairBox q o)
    {C : ℝ} (h : normalizedTotal k ρ o ≤ C) :
    (pairMagnitude k o)^4 ≤ 16 * C^4 * pairCube k ρ o.a := by
  have j : 0 ≤ normalizedTotal k ρ o := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  have e := (pairCube_compare k ρ o.a).1
  rw [floorTerm,g] at e
  rw [pair_magnitude_eq k b,mul_pow,← normalized_fourth k ρ o]
  calc
    _ = 16 * (normalizedTotal k ρ o)^4 * (o.a^32 / 4^8 * cubeSize k ρ o.a) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ j h 4) (by norm_num)) e
      (mul_nonneg (by positivity) (zero_le_one.trans (cubeSize_one ..))) (by positivity)

lemma finite_reverse (a : RelativeTwins k δ ρ) (M : ℕ) (A : ℕ → ℕ → ℕ → Prop) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, ∀ o : Mesh 1, o.a = t → ChoiceBox A M o →
      (pairMagnitude k o)^4 ≤ C * pairCube k ρ t := by
  have y (l : Fin (M+1)) : ∃ C : ℝ, ∀ᶠ t in schedule δ, ∀ o : Mesh 1,
      o.a = t → 0 < l.val → PairBox l o → (pairMagnitude k o)^4 ≤ C * pairCube k ρ t := by
    by_cases m : 0 < l.val
    · obtain ⟨C,c⟩ := relative_band ((relative_twins_iff ..).mp a) m
      refine ⟨16*C^4,?_⟩
      filter_upwards [c,seed_spacing.filter_mono inf_le_left] with t e g o z _ b
      subst t
      exact reverse_pair k ρ g b (e o rfl b)
    exact ⟨0,Eventually.of_forall fun _ _ _ z => (m z).elim⟩
  choose C c using y
  refine ⟨∑ i, |C i|,?_⟩
  filter_upwards [eventually_all.mpr c] with t z o g b
  obtain ⟨i,j,l,_,_,d,_,_,u,_,b,_⟩ := b
  let m : Fin (M+1) := ⟨l,by omega⟩
  exact (z m o g d b).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ m)))
    (pairCube_pos ..).le)

theorem finite_comparison (u : Available A) (a : RelativeTwins k δ (1/(q:ℝ))) (m : 0 < q) :
    ∃ (M : ℕ) (C : ℝ), ∀ᶠ t in schedule δ,
      (∀ o : Mesh 1, o.a = t → ChoiceBox A M o →
        (pairMagnitude k o)^4 ≤ C * pairCube k (1/(q:ℝ)) t) ∧
      (pairCube k (1/(q:ℝ)) t ≤ (M*t^8)^4 ∨
        ∃ o : Mesh 1, o.a = t ∧ ChoiceBox A M o ∧
          pairCube k (1/(q:ℝ)) t ≤ 16 * (M*pairMagnitude k o)^4) := by
  obtain ⟨M,c⟩ := finite_twins u a m
  obtain ⟨C,d⟩ := finite_reverse a M A
  exact ⟨M,C,d.and c⟩

end YMCS.Marked.XJ.Match.Cross.Gram.Board
