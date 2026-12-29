import CrossBudget

/-!
# A within-spacing comparison and a two-point bound

Normalize with the eighth root of one reference cube reading. If the
reference diverges, each bounded physical pair tends to zero in these
units. The normalized eight-point reading of the reference cube cannot
do so. This is a contradiction once the smaller cubes control all the
normalized products.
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
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}

variable {v R : α → ℝ} {B : Label → Prop}
variable {δ : ℝ}

def inverseRoot (x : ℝ) := Real.sqrt (Real.sqrt (Real.sqrt (x⁻¹)))

lemma root_eight {x : ℝ} (p : 0 < x) : |inverseRoot x|^8 = x⁻¹ := by
  rw [abs_of_nonneg (by unfold inverseRoot; positivity : 0 ≤ inverseRoot x),inverseRoot]
  rw [show (8:ℕ) = 2*2*2 by decide,pow_mul,pow_mul]
  simp only [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (inv_nonneg.mpr p.le)]

lemma root_limit {f : α → ℝ} (t : Tendsto f H atTop) :
    Tendsto (fun u => inverseRoot (f u)) H (𝓝 0) := by
  simpa only [inverseRoot,Pi.inv_apply,Real.sqrt_zero] using t.inv_tendsto_atTop.sqrt.sqrt.sqrt

/-- Same spacing on both sides. Each comparison constant can depend
on the smaller box. -/
def RelativeCubes (k : ℤ) (δ ρ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    cubeSize k (1/(q:ℝ)) a ≤ C * cubeSize k ρ a

def PairControl (k : ℤ) (δ : ℝ) :=
  ∀ (v : ℕ → ℝ), Tendsto v atTop (schedule δ) →
    ∀ (p : Label) {L : Period} (h : L ∈ sizes) {σ : ℝ} (s : 0 < σ)
      {w : ℕ → Mesh 1}, AtSpacing v w → Tendsto w atTop (approach thermalNode L) →
    Capped atTop (fun i => localRead k (fun _ => p) (pairAtPole (auxiliary h s (w i))))

lemma RelativeCubes.budget (a : RelativeCubes k δ ρ) (t : Tendsto v H (schedule δ)) :
    WordBudget k H v (fun i => inverseRoot (cubeSize k ρ (v i))) (fun _ => True) := by
  apply budget_of_cubes
  have z : Tendsto (fun q : ℕ => (1:ℝ)/(q:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q b
    exact show (0:ℝ) < 1/q by positivity
  apply z.frequently
  refine a.mono fun q y => ?_
  obtain ⟨C,c⟩ := y
  refine ⟨C,?_⟩
  filter_upwards [t.eventually c] with i l
  have e := zero_lt_one.trans_le (cubeSize_one k ρ (v i))
  rw [root_eight e,inv_mul_le_iff₀ e,mul_comm]
  exact l

lemma PairControl.pole (a : PairControl k δ) {v R : ℕ → ℝ} (t : Tendsto v atTop (schedule δ))
    (z : Tendsto R atTop (𝓝 0)) :
    PoleTest k atTop v R (fun _ => True) := by
  intro p _ L h σ s w g f
  have b := a v t p h s g f
  have q := z.ofReal.pow 2
  rw [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at q
  exact (b.small q).congr fun _ => mul_comm _ _

lemma bad_sequence (f : ℝ → ℝ) (δ : ℝ)
    (b : ¬ ∃ C : ℝ, ∀ᶠ a in schedule δ, f a ≤ C) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (schedule δ) ∧ (∀ i, (meshFor (v i)).a = v i) ∧
      Tendsto (fun i => f (v i)) atTop atTop := by
  have z (m : ℕ) : ∃ a, (∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, a = midSpacing δ M j) ∧
      (meshFor a).a = a ∧ a < 1/((m:ℝ)+1) ∧ (m:ℝ) < f a := by
    have e : ∃ᶠ a in schedule δ, (m:ℝ) < f a := by
      intro q
      exact b ⟨m,q.mono fun _ y => le_of_not_gt y⟩
    have s : ∀ᶠ a in schedule δ, ∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, a = midSpacing δ M j :=
      (show _ from (eventually_mem_set.mpr (mem_principal_self _))).filter_mono inf_le_right
    have r : Tendsto (fun a : ℝ => a) (schedule δ) (𝓝 0) :=
      (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left).trans nhdsWithin_le_nhds
    obtain ⟨a,x,y,g,l⟩ := (e.and_eventually (s.and ((seed_spacing.filter_mono inf_le_left).and
      (r.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(m+1))))))).exists
    exact ⟨a,y,g,l,x⟩
  choose v g using z
  have p (i : ℕ) : 0 < v i := (g i).2.1 ▸ (meshFor (v i)).pos
  have d : Tendsto v atTop (𝓝 0) := squeeze_zero (fun i => (p i).le) (fun i => (g i).2.2.1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v,tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨d,Eventually.of_forall p⟩,
    tendsto_principal.mpr (Eventually.of_forall fun i => (g i).1)⟩,fun i => (g i).2.1,?_⟩
  exact tendsto_atTop_mono (fun i => (g i).2.2.2.le) tendsto_natCast_atTop_atTop


theorem reference_by_decay (a : RelativeCubes k δ ρ)
    (b : ∀ {v R : ℕ → ℝ}, Tendsto v atTop (schedule δ) →
      (∀ i, (meshFor (v i)).a = v i) → Tendsto R atTop (𝓝 0) →
      WordBudget k atTop v R (fun _ => True) → ∀ p : Label,
      Tendsto (fun u => |R u|^8 * ‖test k p (smallCube ρ (v u))‖) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k ρ t ≤ C := by
  by_contra c
  obtain ⟨v,t,g,f⟩ := bad_sequence (cubeSize k ρ) δ c
  let R := fun i => inverseRoot (cubeSize k ρ (v i))
  have e := b t g (root_limit f) (a.budget t)
  have y := ((root_limit f).abs.pow 8).add (e (Cyclic.diag 0)) |>.add (e mixed01)
  simp only [abs_zero,zero_pow (show (8:ℕ) ≠ 0 by decide),zero_add] at y
  have u : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    refine y.congr fun i => ?_
    change |R i|^8 + |R i|^8 * _ + |R i|^8 * _ = _
    have m : |R i|^8 * cubeSize k ρ (v i) = 1 := by
      have p := zero_lt_one.trans_le (cubeSize_one k ρ (v i))
      rw [show |R i|^8 = _ from root_eight p,inv_mul_cancel₀ p.ne']
    simpa only [cubeSize,mul_add,mul_one] using m
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds u)

theorem bound_reference (a : RelativeCubes k δ ρ) (b : PairControl k δ) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k ρ t ≤ C := by
  refine reference_by_decay a ?_
  intro v R t g y u p
  have d : Invisible k atTop v R (fun _ => True) :=
    (pole_iff_invisible (B:=fun _ => True) u (fun _ _ => trivial)).mp (b.pole t y)
  exact vanishing_cube d r p (t.mono_right inf_le_left) (fun i => g i)

theorem bounds_from_reference (a : RelativeCubes k δ ρ) (p : 0 < δ)
    (b : ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k ρ t ≤ C) : Bounds k := by
  obtain ⟨C,c⟩ := b
  apply (schedule_iff_bounds k p).mp
  refine a.mono fun q z => ?_
  obtain ⟨M,m⟩ := z
  have u (l : Label) : Capped (schedule δ) (test k l ∘ smallCube (1/(q:ℝ))) := by
    refine ⟨|M| * C,?_⟩
    filter_upwards [c,m] with t f g
    exact (test_under_size k _ _ l).trans (g.trans (mul_le_mul (le_abs_self _) f
      (zero_le_one.trans (cubeSize_one ..)) (abs_nonneg _)))
  exact ⟨u _,u _⟩

theorem bounds_of_relative (a : RelativeCubes k δ ρ) (b : PairControl k δ)
    (r : 0 < ρ) (p : 0 < δ) : Bounds k :=
  bounds_from_reference a p (bound_reference a b r)

lemma relative_of_bounds (a : Bounds k) (δ ρ : ℝ) : RelativeCubes k δ ρ := by
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q l
  obtain ⟨⟨C,c⟩,⟨D,d⟩⟩ := cubes_of_bounds a (show 0 < 1/(q:ℝ) by positivity)
  refine ⟨1+|C|+|D|,?_⟩
  filter_upwards [c.filter_mono inf_le_left,d.filter_mono inf_le_left] with t u v
  exact (add_le_add (add_le_add le_rfl (u.trans (le_abs_self C))) (v.trans (le_abs_self D))).trans
    (le_mul_of_one_le_right (by positivity) (cubeSize_one ..))

lemma pairs_of_bounds (a : Bounds k) (δ : ℝ) : PairControl k δ := by
  intro v t p L h σ s w g f
  let X := singlePoint L
  have j : X ∈ separated 1 := one_clear h
  let x := Marks.model w X
  have d : x.Approaches atTop X := Marks.model_limit j.1 f
  have l := nudge_limit j.1 d (middle_tiny s d 0)
  obtain ⟨C,c⟩ := amplitude_cap (physical_budget a atTop v) (p:=p) trivial j s
    (singleton_slice X 0) g l
  refine ⟨C^2,?_⟩
  filter_upwards [c] with i e
  rw [diameter_eq,abs_one,one_mul] at e
  rw [← diameter_norm]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2

theorem relative_criterion (k : ℤ) (p : 0 < δ) (r : 0 < ρ) :
    Bounds k ↔ PairControl k δ ∧ RelativeCubes k δ ρ := by
  exact ⟨fun a => ⟨pairs_of_bounds a δ,relative_of_bounds a δ ρ⟩,
    fun h => bounds_of_relative h.2 h.1 r p⟩

theorem relative_compactness (k : ℤ) (p : 0 < δ) (r : 0 < ρ) :
    PhysicalCompact k ↔ PairControl k.natAbs δ ∧ RelativeCubes k.natAbs δ ρ := by
  rw [physical_of_bounds,relative_criterion k.natAbs p r]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
