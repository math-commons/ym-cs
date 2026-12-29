import CrossJets

/-!
# A sparse reflected-square criterion

Only two labels and powers of two through twice the logarithmic
depth are needed. The data are direct squared norms of differences
of the face insertion, starting at the exactly antipodal orbit.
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


variable {o : Mesh 1} {k : ℤ} {δ ρ : ℝ}

lemma depth_small (b s : ℕ) :
    Tendsto (fun a : ℝ => a * (logDepth b s a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let F := 𝓝[>] (0:ℝ)
  let d := fun a : ℝ => Nat.log 2 ⌊a⁻¹⌋₊
  have t : Tendsto (fun a : ℝ => ⌊a⁻¹⌋₊) F atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have y : Tendsto d F atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [t.eventually (eventually_ge_atTop (2^i))] with a q
    exact Nat.le_log_of_pow_le (by decide) q
  have z := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).comp y
  simp only [Function.comp_def,pow_one] at z
  have v : Tendsto (fun a : ℝ => a * (d a:ℝ)) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a u
      exact mul_nonneg (show 0 < a from u).le (by positivity)
    filter_upwards [self_mem_nhdsWithin,t.eventually (eventually_ge_atTop 1)] with a u l
    have p : 0 < a := u
    have e : (2:ℝ)^d a ≤ a⁻¹ :=
      (show (2:ℝ)^d a ≤ (⌊a⁻¹⌋₊:ℝ) by
        exact_mod_cast Nat.pow_log_le_self 2 (show ⌊a⁻¹⌋₊ ≠ 0 by omega)).trans
        (Nat.floor_le (by positivity))
    have h := (le_div_iff₀ p).mp (show (2:ℝ)^d a ≤ 1/a by rwa [one_div])
    rw [le_div_iff₀ (by positivity),mul_right_comm,mul_comm a]
    exact mul_le_of_le_one_left (by positivity) h
  have q : Tendsto (fun a : ℝ => a) F (𝓝 0) := nhdsWithin_le_nhds
  have g := ((v.add q).const_mul 2).mul_const ((b:ℝ)+s)
  rw [zero_add,mul_zero,zero_mul] at g
  refine g.congr fun a => ?_
  unfold logDepth d
  push_cast
  ring

lemma enough_room (r : 0 < ρ) (s : ℕ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 32*logDepth 24 s a ≤ targetSteps (smallCube ρ a) := by
  have g := (depth_small 24 s).const_mul 64
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds r),self_mem_nhdsWithin] with a u y
  have p : 0 < a := y
  have t : 64 * logDepth 24 s a ≤ ⌊ρ/a⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ p]
    push_cast
    linarith
  have h : ((smallCube ρ a).sides 2).val = 4*(⌊ρ/a⌋₊+1)+18 := rfl
  unfold targetSteps middle
  omega

def squareCost (k : ℤ) (p : Label) (o : Mesh 1) (j : ℕ) :=
  ((outerSteps o).choose j:ℝ) *
    normRP (beta 1 o.a) k (jump (planePath k p o (endpoint o)) (j/2) (middle o))^2

lemma squareCost_nonneg (k : ℤ) (p : Label) (o : Mesh 1) (j : ℕ) :
    0 ≤ squareCost k p o j := by unfold squareCost; positivity

lemma face_safe (k : ℤ) (p : Label) (h : CenterRoom o) :
    (planePath k p o (endpoint o)).Safe h.cut (middle o) (outerSteps o) := by
  intro t l u
  exact front_early k p h.cut (time_room (h.cut) (h.ticks l u).1 (h.ticks l u).2) face_front

lemma squareCost_eq (k : ℤ) (p : Label) (h : CenterRoom o) {j : ℕ} (z : Even j) :
    squareCost k p o j = addend (faceLine k p o) (middle o) (outerSteps o) j := by
  by_cases v : j ≤ outerSteps o
  · have g := jump_square _ (beta_pos o).le k _ (face_safe k p h) (j/2) (by omega)
    obtain ⟨w,e⟩ := z
    rw [show 2*(j/2) = j by omega] at g
    rw [squareCost,addend,faceLine,g]
  simp only [squareCost,addend,Nat.choose_eq_zero_of_lt (not_le.mp v),Nat.cast_zero,zero_mul]


theorem squareCost_le (k : ℤ) (p : Label) (h : CenterRoom o) {j : ℕ} (z : Even j) :
    squareCost k p o j ≤ outside k p o := by
  have b := face_absolute k p h
  rw [squareCost_eq k p h z,← at_outside k p h]
  exact (b.single le_rfl (Nat.lt_succ_self j)).trans (b.upper le_rfl _)

def SquaresAt (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) (C : ℝ) :=
  ∀ j ≤ 2*d, SparseOrder j → squareCost k p o j ≤ C

theorem sum_of_squares (k : ℤ) (p : Label) (h : CenterRoom o) {d : ℕ} (u : 1 ≤ d)
    (g : 32*d ≤ targetSteps o) {C : ℝ} (y : SquaresAt k p o d C) :
    centerSum k p o d ≤ 66*C := by
  have t := (squareCost_nonneg k p o 0).trans (y 0 (by omega) (Or.inl rfl))
  refine sparse_sum _ (beta_pos o).le k _ (face_safe k p h)
    (face_even k p h) h.ratio u g t ?_
  intro j a z
  exact (squareCost_eq k p h z.even).symm.le.trans (y j a z)

/-- For every positive fixed margin, a direct estimate of the
full scaled product from the sparse tests with an additive error
at any prescribed power. The error constant is independent of C. -/
theorem sparse_approx (k : ℤ) (p : Label) (r : 0 < ρ) (s : ℕ) :
    ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ C : ℝ,
      SquaresAt k p (smallCube ρ a) (logDepth 24 s a) C →
      ‖test k p (smallCube ρ a)‖ ≤ 66*C + M*a^s := by
  obtain ⟨M,u⟩ := center_approx k p r
  refine ⟨M,?_⟩
  filter_upwards [room_small r,enough_room r s,u] with a h g q C z
  have w : 1 ≤ logDepth 24 s a := Nat.one_le_iff_ne_zero.mpr (by unfold logDepth; positivity)
  have b := sum_of_squares k p h w g z
  linarith only [b,(q s).2]

def SparseBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    let o := smallCube (1/(q:ℝ)) a
    SquaresAt k (Cyclic.diag 0) o (logDepth 24 0 a) C ∧
    SquaresAt k mixed01 o (logDepth 24 0 a) C

lemma sparse_cap (k : ℤ) (p : Label) (r : 0 < ρ) {C : ℝ}
    (y : ∀ᶠ a in schedule δ, SquaresAt k p (smallCube ρ a) (logDepth 24 0 a) C) :
    Capped (schedule δ) (test k p ∘ smallCube ρ) := by
  obtain ⟨M,u⟩ := sparse_approx k p r 0
  refine ⟨66*C+M,?_⟩
  filter_upwards [y,u.filter_mono (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left)] with a b z
  simpa only [Function.comp_apply,pow_zero,mul_one] using z C b

theorem sparse_iff_bounds (k : ℤ) (z : 0 < δ) : SparseBound k δ ↔ Bounds k := by
  constructor
  · intro b
    apply (schedule_iff_bounds _ z).mp
    refine (b.and_eventually (eventually_gt_atTop 0)).mono fun q h => ?_
    obtain ⟨⟨C,c⟩,y⟩ := h
    have u : 0 < 1/(q:ℝ) := by positivity
    exact ⟨sparse_cap _ _ u (C:=C) (c.mono fun _ g => g.1),
      sparse_cap _ _ u (C:=C) (c.mono fun _ g => g.2)⟩
  intro b
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q g
  have u : 0 < 1/(q:ℝ) := by positivity
  obtain ⟨M,m⟩ := outside_cap b (Cyclic.diag 0) u
  obtain ⟨D,d⟩ := outside_cap b mixed01 u
  refine ⟨max M D,Eventually.filter_mono inf_le_left ?_⟩
  filter_upwards [m,d,room_small u] with a f y h
  exact ⟨fun _ _ w => (squareCost_le k _ h w.even).trans (f.trans (le_max_left ..)),
    fun _ _ w => (squareCost_le k _ h w.even).trans (y.trans (le_max_right ..))⟩

theorem sparse_compactness (k : ℤ) (v : 0 < δ) :
    PhysicalCompact k ↔ SparseBound k.natAbs δ := by
  rw [physical_of_bounds,sparse_iff_bounds _ v]

theorem sparse_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (f : SampleLists D) (z : 0 < δ) :
    FixedTorusLimit g k R ↔ SparseBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f z,sparse_iff_bounds _ z]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
