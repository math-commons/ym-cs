import CrossPolar

/-!
# A two-channel test in one rectangle orientation

Compare the diagonal entry 00 and the mixed entry 01 with their
half-period translates. Only these two channels are needed even when
the torus is not invariant under a cyclic rotation.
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
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {G : (α → Mesh 1) → Prop}

theorem OneLeg.pole (b : OneLeg G k H v R p) (h : L ∈ sizes) (r : 0 < ρ)
    (l : G w) (f : AtSpacing v w) (t : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun u => (R u:ℂ)^2 * pairValue k p (auxiliary h r (w u))) H (𝓝 0) := by
  let X := singlePoint L
  have j : X ∈ separated 1 := one_clear h
  let x := Marks.model w X
  have d : x.Approaches H X := Marks.model_limit j.1 t
  have m := (b j r l f (nudge_limit j.1 d (middle_tiny r d 0)) 0).congr (diameter_eq k R j.1 r p x 0)
  have y := m.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at y
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine y.congr fun u => ?_
  rw [mul_pow,diameter_norm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem polar_widths (a : WordBudget k H v R (fun _ => True))
    (b : DirectionTest Listed k H v R (Cyclic.diag 0))
    (c : DirectionTest Listed k H v R mixed01) : Widths k H v R := by
  intro w l f L h t
  apply Eventually.frequently
  filter_upwards with q r p
  exact OneLeg.pole (two_directions listed_meshes a b c p) h r l f t

def PolarTest (k : ℤ) (δ : ℝ) :=
  ∀ i j : ℕ, 0 < i → 0 < j → ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    ∀ o : Mesh 1, o.a = a → PairBox q o → (o.sides 0).val = sideIndex i a →
      (o.sides 1).val = sideIndex j a →
        ‖polarIntegral k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * a^8)

theorem polar_of_fixed (b : FixedPairs k δ) : PolarTest k δ := by
  intro i j d e
  refine (b i j d e).mono fun q u => ?_
  obtain ⟨C,c⟩ := u
  refine ⟨C,?_⟩
  filter_upwards [c] with a z o f g x y
  subst a
  exact (polar_le k g C).mpr ((polar_le_total ..).trans ((signed_le k g C).mp (z o rfl g x y)))

def ProbeLabel (p : Label) := p = Cyclic.diag 0 ∨ p = mixed01

lemma ProbeLabel.le (z : ProbeLabel p) (k : ℤ) (o : Mesh 1) : ‖pairValue k p o‖ ≤ polarSize k o := by
  rcases z with rfl|rfl
  · exact le_add_of_nonneg_right (norm_nonneg _)
  exact le_add_of_nonneg_left (norm_nonneg _)

lemma PolarTest.probe (b : PolarTest k δ) (z : ProbeLabel p) (t : Tendsto v H (schedule δ))
    (y : Tendsto R H (𝓝 0)) : DirectionTest Listed k H v R p := by
  intro w l g L h f
  obtain ⟨i,d,u⟩ := l 0
  obtain ⟨j,e,m⟩ := l 1
  refine ((b i j d e).and_eventually (band_widths h)).mono fun q a r => ?_
  obtain ⟨⟨C,c⟩,s⟩ := a
  have a' : Capped H (fun a => pairValue k p (auxiliary h r (w a))) := by
    refine ⟨8*C,?_⟩
    filter_upwards [t.eventually c,eventually_box h r (s r) f] with a j' B
    let o := auxiliary h r (w a)
    have k₀ : o.a = v a := g a
    have k₁ : (o.sides 0).val = sideIndex i (v a) := by
      rw [← g a]
      exact (congrArg Subtype.val (full_width (w a) (1/(q:ℝ)) (by decide : (0:Axis) ≠ 2))).trans (u a)
    have k₂ : (o.sides 1).val = sideIndex j (v a) := by
      rw [← g a]
      exact (congrArg Subtype.val (full_width (w a) (1/(q:ℝ)) (by decide : (1:Axis) ≠ 2))).trans (m a)
    have e' := j' o k₀ B k₁ k₂
    rw [← k₀] at e'
    exact (z.le k o).trans ((polar_le k B C).mp e')
  have a'' := y.ofReal.pow 2
  rw [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at a''
  exact (a'.small a'').congr fun _ => mul_comm _ _

theorem polar_reference (a : RelativeCubes k δ (1/(q:ℝ))) (b : PolarTest k δ) (m : 0 < q) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k (1/(q:ℝ)) t ≤ C := by
  refine reference_by_decay a ?_
  intro v R t g y u p
  refine cube_of_words (by positivity) p ?_ (t.mono_right inf_le_left)
  intro n X c h x z
  have s : Thin X n 2 := fun U _ => by simpa only [Fintype.card_fin] using card_le_univ U
  have d : Widths k atTop v R :=
    polar_widths u (b.probe (Or.inl rfl) t y) (b.probe (Or.inr rfl) t y)
  exact listed_null u d n 2 p c s h (reference_listed m g) (fun i => g i) z

theorem polar_criterion (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    Bounds k ↔ PolarTest k δ ∧ RelativeTwins k δ (1/(q:ℝ)) := by
  rw [relative_twins_iff]
  refine ⟨fun a => ⟨polar_of_fixed (fixed_of_grid (grid_of_bounds a δ)),relative_of_bounds a δ _⟩,?_⟩
  exact fun y => bounds_from_reference y.2 p (polar_reference y.2 y.1 m)

theorem polar_compactness (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    PhysicalCompact k ↔ PolarTest k.natAbs δ ∧ RelativeTwins k.natAbs δ (1/(q:ℝ)) := by
  rw [physical_of_bounds,polar_criterion _ p m]

theorem polar_construction (k : ℤ) {g R δ : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) (m : 0 < q) :
    FixedTorusLimit g k R ↔ (PolarTest k.natAbs δ ∧ RelativeTwins k.natAbs δ (1/(q:ℝ))) ∧
      ThreeLimits k.natAbs δ B D := by
  rw [mean_free_construction k u v b d p,← twin_compactness k p,polar_compactness _ p m]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
