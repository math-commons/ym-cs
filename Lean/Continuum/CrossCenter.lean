import CrossNewton

/-!
# Reconstructing the cube from a thin neighborhood of opposite faces

On N = 4c+2 sites the link-reflected partner of c is exactly half
a period away. Expand in the time coordinate about this symmetric
point. An auxiliary orbit at one thirty-second of the period supplies
an unconditional bound on the remainder.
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


variable {o : Mesh 1} {k : ℤ} {δ ρ : ℝ} {l : ℕ}

def middle (o : Mesh 1) := (o.sides 2).val / 4
def targetSteps (o : Mesh 1) := middle o - (o.sides 2).val / 8
def outerSteps (o : Mesh 1) := middle o - (o.sides 2).val / 32

def outsideSite (o : Mesh 1) := setAxis (endpoint o) 2 ((o.sides 2).val / 32 : ℕ)
def outside (k : ℤ) (p : Label) (o : Mesh 1) := ‖read k p o (outsideSite o) univ‖

def faceLine (k : ℤ) (p : Label) (o : Mesh 1) :=
  (planePath k p o (endpoint o)).valAt (beta 1 o.a) k

/-- Time count and clearance needed for the expansion. -/
def CenterRoom (o : Mesh 1) := (o.sides 2).val = 4 * middle o + 2 ∧ 96 ≤ (o.sides 2).val

lemma room_small (r : 0 < ρ) : ∀ᶠ a in 𝓝[>] (0:ℝ), CenterRoom (smallCube ρ a) := by
  have z : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  filter_upwards [(reciprocal_limit z (cube_limit r) 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/96))] with a h
  have b := ((smallCube ρ a).sides 2).pos
  have d : 0 < (((smallCube ρ a).sides 2).val:ℝ) := Nat.cast_pos.mpr b
  change 1 / (((smallCube ρ a).sides 2).val:ℝ) < 1/96 at h
  field_simp at h
  norm_cast at h
  change (96:ℕ) < ((smallCube ρ a).sides 2).val at h
  constructor
  · have u : ((smallCube ρ a).sides 2).val = 4*(⌊ρ/a⌋₊+1)+18 := rfl
    unfold middle
    omega
  exact h.le

lemma CenterRoom.cut (h : CenterRoom o) : Cut o.sides (2*middle o) := by
  unfold Cut
  have := h.1
  omega

lemma CenterRoom.ratio (h : CenterRoom o) : 3*targetSteps o ≤ 2*outerSteps o := by
  obtain ⟨a,b⟩ := h
  unfold targetSteps outerSteps
  omega

lemma CenterRoom.ticks (h : CenterRoom o) {t : ℤ}
    (l : (middle o:ℤ) - outerSteps o ≤ t) (u : t ≤ (middle o:ℤ) + outerSteps o) :
    2 ≤ t ∧ t+2 < (↑(2 * middle o : ℕ):ℤ) := by
  obtain ⟨a,b⟩ := h
  unfold outerSteps at *
  omega

lemma face_eq (k : ℤ) (p : Label) (h : CenterRoom o) {t : ℤ}
    (l : (middle o:ℤ) - outerSteps o ≤ t) (u : t ≤ (middle o:ℤ) + outerSteps o) :
    faceLine k p o t = ‖read k p o (setAxis (endpoint o) 2 t) univ‖ :=
  (full_square k p o _ h.cut (h.ticks l u).1 (h.ticks l u).2).symm

lemma face_even (k : ℤ) (p : Label) (h : CenterRoom o) :
    SymmetricAt (faceLine k p o) (middle o) (outerSteps o) := by
  intro i a
  rw [face_eq k p h (by omega) (by omega),face_eq k p h (by omega) (by omega),
    show (middle o:ℤ)-i = ↑(2*middle o:ℕ)-((middle o:ℤ)+i) by omega,
    endpoint_symmetry k p o _ h.cut]

theorem face_absolute (k : ℤ) (p : Label) (h : CenterRoom o) :
    AbsoluteAt (faceLine k p o) (middle o) (outerSteps o) := by
  refine absolute_path _ (beta_pos o).le _ _ (e:=h.cut) ?_ (face_even k p h)
  intro t l u
  exact front_early k p h.cut (time_room (h.cut) (h.ticks l u).1 (h.ticks l u).2) face_front

lemma at_target (k : ℤ) (p : Label) (h : CenterRoom o) :
    faceLine k p o (middle o + (targetSteps o:ℤ)) = ‖test k p o‖ := by
  have q := h.ratio
  rw [← face_even k p h (targetSteps o) (by omega),face_eq k p h (by omega) (by omega)]
  have f : (middle o:ℤ)-targetSteps o = ((endpoint o 2).val:ℤ) := by
    obtain ⟨a,b⟩ := h
    unfold endpoint targetSteps
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  rw [f,set_val]
  rfl

lemma at_outside (k : ℤ) (p : Label) (h : CenterRoom o) :
    faceLine k p o (middle o + (outerSteps o:ℤ)) = outside k p o := by
  rw [← face_even k p h (outerSteps o) le_rfl,face_eq k p h (by omega) (by omega)]
  have f : (middle o:ℤ)-outerSteps o = (↑((o.sides 2).val / 32:ℕ):ℤ) := by
    obtain ⟨a,b⟩ := h
    unfold outerSteps
    omega
  rw [f]
  rfl


def edgeFraction (j : Axis) : ℝ := if j = 2 then 1/32 else 1/8

lemma outside_limit (r : 0 < ρ) (i : Axis) :
    Tendsto (fun a => ((outsideSite (smallCube ρ a) i).val:ℝ) /
      ((smallCube ρ a).sides i).val) (𝓝[>] (0:ℝ)) (𝓝 (edgeFraction i)) := by
  have z : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  by_cases e : i = 2
  · subst i
    simp only [edgeFraction,outsideSite,setAxis,if_true,Int.cast_natCast]
    have g := (tendsto_const_nhds (x:=(1:ℝ)/32)).sub (reciprocal_limit z (cube_limit r) 2)
    rw [sub_zero] at g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_
    · filter_upwards with a
      have b := ((smallCube ρ a).sides 2).pos
      have v : 0 < (((smallCube ρ a).sides 2).val:ℝ) := Nat.cast_pos.mpr b
      rw [ZMod.val_natCast_of_lt (by omega)]
      field_simp
      rw [sub_le_iff_le_add]
      norm_cast
      omega
    filter_upwards with a
    have b := ((smallCube ρ a).sides 2).pos
    have v : 0 < (((smallCube ρ a).sides 2).val:ℝ) := Nat.cast_pos.mpr b
    rw [ZMod.val_natCast_of_lt (by omega)]
    field_simp
    norm_cast
    omega
  simp only [edgeFraction,outsideSite,setAxis,e,if_false]
  exact endpoint_limit z (cube_limit r) i

lemma outside_cap (b : Bounds k) (p : Label) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), outside k p (smallCube ρ a) ≤ C := by
  have z : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  exact vertex_cap b z p (d:=edgeFraction) (fun _ => by unfold edgeFraction; split <;> norm_num)
    (fun a => outsideSite (smallCube ρ a)) (cube_limit r) (outside_limit r)

lemma outside_coarse (k : ℤ) (p : Label) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), a^24 * outside k p (smallCube ρ a) ≤ C := by
  let L : Period := fun _ => 4*ρ
  let w := smallCube ρ
  let e := (Fintype.equivFin Vertex).symm
  have h : L ∈ sizes := fun _ => mul_pos (by norm_num) r
  have y : Tendsto w (𝓝[>] (0:ℝ)) (approach thermalNode L) := cube_limit r
  have t := vertices_limit h e (fun a => outsideSite (w a)) y (outside_limit r)
  obtain ⟨V,K,_,b⟩ := word_hot k (fun _ => p)
    (show (vertices L e edgeFraction).1 ∈ sizes from h) 0
  refine ⟨|K| * 4^24,?_⟩
  filter_upwards [t.eventually b,seed_spacing] with a z g
  have u : (w a).a = a := g
  have l := z.value _ (cell_in _)
  rw [← curve_read,show 3 * Fintype.card Vertex = 24 by rw [vertex_count]] at l
  have q : 0 < a := u ▸ (w a).pos
  have m : a * scaleCount (w a) ≤ 4 := by
    have j := (le_div_iff₀ (count_positive (w a))).mp (step_bound (w a))
    rwa [u] at j
  rw [outside,full_read k p _ _ e]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ a^24)).trans ?_
  change a^24 * (K * scaleCount (w a)^24) ≤ _
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (mul_nonneg q.le
    (count_positive (w a)).le) m 24) (by positivity) (abs_nonneg _)

def centerTerm (k : ℤ) (p : Label) (o : Mesh 1) (j : ℕ) :=
  addend (faceLine k p o) (middle o) (targetSteps o) j

def centerSum (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :=
  ∑ j ∈ range d, centerTerm k p o j

theorem center_term_bound (k : ℤ) (p : Label) (h : CenterRoom o) (j : ℕ) :
    0 ≤ centerTerm k p o j ∧ (3/2:ℝ)^j * centerTerm k p o j ≤ outside k p o := by
  have y := h.ratio
  rw [← at_outside k p h]
  exact ⟨(face_absolute k p h).nonneg (by omega) j,(face_absolute k p h).single_bound y j⟩

theorem center_remainder (k : ℤ) (p : Label) (h : CenterRoom o) (d : ℕ) :
    0 ≤ ‖test k p o‖ - centerSum k p o d ∧
    (3/2:ℝ)^d * (‖test k p o‖ - centerSum k p o d) ≤ outside k p o := by
  rw [← at_target k p h,← at_outside k p h]
  exact (face_absolute k p h).remainder h.ratio d

/-- No compactness hypothesis, no subsequence and no restriction to
the spacing schedule. The larger reading only needs the coarse bound. -/
theorem center_approx (k : ℤ) (p : Label) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ,
      let o := smallCube ρ a
      0 ≤ ‖test k p o‖ - centerSum k p o (logDepth 24 s a) ∧
      ‖test k p o‖ - centerSum k p o (logDepth 24 s a) ≤ C * a^s := by
  obtain ⟨C,c⟩ := outside_coarse k p r
  refine ⟨C,?_⟩
  filter_upwards [room_small r,c,self_mem_nhdsWithin] with a h z v s
  dsimp only
  rw [← at_target k p h]
  rw [← at_outside k p h] at z
  exact (face_absolute k p h).log_remainder h.ratio 24 s v z


/-- The centered difference test stops at logarithmic depth. No sum
or information about higher orders is required in this hypothesis. -/
def CenterBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ, ∀ p : Label,
    p = Cyclic.diag 0 ∨ p = mixed01 → ∀ j < logDepth 24 0 a,
      (3/2:ℝ)^j * centerTerm k p (smallCube (1/(q:ℝ)) a) j ≤ C

lemma center_to_sum (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) {C : ℝ}
    (z : 0 ≤ C) (h : ∀ j < d, (3/2:ℝ)^j * centerTerm k p o j ≤ C) :
    centerSum k p o d ≤ 3*C := by
  have b : centerSum k p o d ≤ ∑ j ∈ range d, (2/3:ℝ)^j * C := by
    apply sum_le_sum
    intro j u
    have g := mul_le_mul_of_nonneg_left (h j (mem_range.mp u)) (by positivity : 0 ≤ (2/3:ℝ)^j)
    rw [← mul_assoc,← mul_pow,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_pow,one_mul] at g
    exact g
  refine b.trans ?_
  rw [← sum_mul,geom_sum_eq (by norm_num : (2/3:ℝ) ≠ 1)]
  apply mul_le_mul_of_nonneg_right _ z
  rw [div_le_iff_of_neg (by norm_num : (2/3:ℝ)-1 < 0)]
  linarith only [show 0 ≤ (2/3:ℝ)^d by positivity]

lemma center_gives_cap (k : ℤ) (p : Label) (r : 0 < ρ) {C : ℝ}
    (y : ∀ᶠ a in schedule δ, ∀ j < logDepth 24 0 a,
      (3/2:ℝ)^j * centerTerm k p (smallCube ρ a) j ≤ C) :
    Capped (schedule δ) (test k p ∘ smallCube ρ) := by
  obtain ⟨M,u⟩ := center_approx k p r
  refine ⟨3*|C| + M,?_⟩
  filter_upwards [y,u.filter_mono (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left)] with a b z
  have e := (z 0).2
  rw [pow_zero,mul_one] at e
  rw [Function.comp_apply]
  have t := center_to_sum k p (smallCube ρ a) (logDepth 24 0 a) (abs_nonneg C)
    (fun j h => (b j h).trans (le_abs_self _))
  linarith

theorem center_iff_bounds (k : ℤ) (v : 0 < δ) : CenterBound k δ ↔ Bounds k := by
  constructor
  · intro b
    apply (schedule_iff_bounds _ v).mp
    refine (b.and_eventually (eventually_gt_atTop 0)).mono fun q h => ?_
    obtain ⟨⟨C,c⟩,z⟩ := h
    have u : 0 < 1/(q:ℝ) := by positivity
    exact ⟨center_gives_cap _ _ u (C:=C) (c.mono fun _ g => g _ (Or.inl rfl)),
      center_gives_cap _ _ u (C:=C) (c.mono fun _ g => g _ (Or.inr rfl))⟩
  intro b
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q z
  have u : 0 < 1/(q:ℝ) := by positivity
  obtain ⟨M,m⟩ := outside_cap b (Cyclic.diag 0) u
  obtain ⟨D,d⟩ := outside_cap b mixed01 u
  refine ⟨max M D,Eventually.filter_mono inf_le_left ?_⟩
  filter_upwards [m,d,room_small u] with a f g h p t j _
  refine (center_term_bound k p h j).2.trans ?_
  rcases t with rfl|rfl
  · exact f.trans (le_max_left ..)
  exact g.trans (le_max_right ..)

theorem center_compactness (k : ℤ) (v : 0 < δ) :
    PhysicalCompact k ↔ CenterBound k.natAbs δ := by
  rw [physical_of_bounds,center_iff_bounds _ v]

theorem center_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (f : SampleLists D) (z : 0 < δ) :
    FixedTorusLimit g k R ↔ CenterBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f z,center_iff_bounds _ z]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
