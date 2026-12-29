import CrossSteps

/-!
# A macroscopic average for the compactness estimate

Choose the two coordinates on each axis independently from opposite
reflected windows. The eight corners share coordinates, and no two
can coincide. Each reading is a translate of a full chessboard.
This permits averaging inside the signed expectation.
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


variable {N : Shape} {o : Mesh 1} {k : ℤ} {δ ρ : ℝ} {l : ℕ}

/-- Each of the six choices takes l values. -/
abbrev Pick (l : ℕ) := Axis → Bool → Fin l

def windowSite (s : Pick l) (v : Vertex) : Site N :=
  fun j => if v j then -↑(2*(l+(s j true).val))-1 else ↑(2*(l+(s j false).val))

def centerIndex (s : Pick l) (j : Axis) :=
  2*l+(s j false).val+(s j true).val

def centerSite (N : Shape) (s : Pick l) : Site N := fun j => ↑(centerIndex s j)

def offsetSite (N : Shape) (s : Pick l) : Site N :=
  fun j => ↑(s j false).val - ↑(s j true).val

lemma window_translate (s : Pick l) (v : Vertex) :
    (windowSite s v : Site N) = site (centerSite N s) v + offsetSite N s := by
  funext j
  cases c : v j <;> simp [site,windowSite,centerSite,centerIndex,offsetSite,c] <;> ring

lemma window_read (k : ℤ) (p : Label) (o : Mesh 1) (s : Pick l) :
    expectation (beta 1 o.a) k (fun U : Field o.sides => ∏ v : Vertex,
      localQ o.a (beta 1 o.a) k p (windowSite s v) U) =
      read k p o (centerSite o.sides s) univ := by
  rw [read,same_expectation (slide_law (offsetSite o.sides s))
    (fun U => density_slide _ U (beta 1 o.a) k) _ (cont_insert ..)]
  simp only [insertions,window_translate,q_move]

lemma box_positive (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    (read k p o x univ).re = ‖read k p o x univ‖ := by
  obtain ⟨r,e,b⟩ := h 2
  have g := (front_early (o:=o) (x:=x) k p (r:=r) e b face_front).pos (beta_pos o).le k
  have q : parity 2 p ^ 4 = 1 := by unfold parity; split <;> norm_num
  rw [pair_read_eq k p o _ face_front face_front,face_join,prod_const,face_count,q,one_mul] at g
  obtain ⟨a,c⟩ := Complex.nonneg_iff.mp g
  have z : read k p o x univ = ((read k p o x univ).re : ℂ) := Complex.ext rfl c.symm
  conv_rhs => rw [z,Complex.norm_real,Real.norm_of_nonneg a]

lemma outside_bound (k : ℤ) (p : Label) (o : Mesh 1) (x y : Site o.sides)
    (h : ∀ j, ∃ r : ℕ, (o.sides j).val = r+1+r+1 ∧ 2 < (y j).val ∧
      (y j).val ≤ (x j).val ∧ (x j).val + (y j).val ≤ r) :
    ‖read k p o x univ‖ ≤ ‖read k p o y univ‖ := by
  let z (J : Finset Axis) : Site o.sides := fun j => if j ∈ J then y j else x j
  have g (J : Finset Axis) : ‖read k p o x univ‖ ≤ ‖read k p o (z J) univ‖ := by
    induction J using Finset.induction_on with
    | empty =>
      have e : z ∅ = x := by funext a; simp [z]
      rw [e]
    | @insert j J u ih =>
      obtain ⟨r,e,a,b,c⟩ := h j
      have d : z J j = x j := if_neg u
      have t : z (insert j J) = setAxis (z J) j (y j).val := by
        funext i
        by_cases v : i = j
        · subst i; simp [setAxis,z]
        simp [setAxis,z,v]
      rw [t]
      exact ih.trans (reduce_axis j k p o (z J) r _ e a (by rwa [d]) (by rwa [d]))
  have v : z univ = y := by funext a; simp [z]
  exact v ▸ g univ


def WindowFits (o : Mesh 1) (l : ℕ) :=
  2 ≤ l ∧ ∀ j, ∃ r : ℕ, (o.sides j).val = r+1+r+1 ∧ (o.sides j).val / 32 = l

def innerSite (N : Shape) (l : ℕ) : Site N := fun _ => ↑(2*l)

lemma window_range (h : WindowFits o l) (s : Pick l) (j : Axis) :
    ∃ r : ℕ, (o.sides j).val = r+1+r+1 ∧
    (innerSite o.sides l j).val = 2*l ∧ 2*l ≤ (centerSite o.sides s j).val ∧
    (centerSite o.sides s j).val ≤ (endpoint o j).val ∧ 2*(endpoint o j).val ≤ r := by
  obtain ⟨r,e,b⟩ := h.2 j
  have y := h.1
  have u := (s j true).isLt
  have v := (s j false).isLt
  refine ⟨r,e,?_⟩
  unfold innerSite centerSite endpoint centerIndex
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)]
  omega

lemma window_interior (h : WindowFits o l) (s : Pick l) : Interior (centerSite o.sides s) := by
  intro j
  obtain ⟨r,e,_,a,b,c⟩ := window_range h s j
  have u := h.1
  exact ⟨r,e,by omega,by omega⟩

theorem window_comparison (k : ℤ) (p : Label) (h : WindowFits o l) (s : Pick l) :
    ‖test k p o‖ ≤ (read k p o (centerSite o.sides s) univ).re ∧
    (read k p o (centerSite o.sides s) univ).re ≤ ‖read k p o (innerSite o.sides l) univ‖ := by
  rw [box_positive _ _ _ _ (window_interior h s)]
  constructor <;> apply outside_bound <;> intro j <;>
    obtain ⟨r,e,a,b,c,d⟩ := window_range h s j <;> have u := h.1 <;>
    exact ⟨r,e,by omega,by omega,by omega⟩

/-- A single observable of the gauge configuration. Each insertion
is evaluated at the actual box mean. -/
def boxWord (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) (U : Field o.sides) : ℂ :=
  ∑ s : Pick l, ∏ v : Vertex,
    (baseY (windowSite s v) p U - baseMean (beta 1 o.a) k (windowSite (N:=o.sides) s v) p)

def boxMean (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) :=
  (expectation (beta 1 o.a) k (boxWord k p o l)).re / (l:ℝ)^6

lemma picks_count (l : ℕ) : Fintype.card (Pick l) = l^6 := by
  simp [Pick,Axis,← pow_mul]

lemma boxWord_eq (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) :
    expectation (beta 1 o.a) k (boxWord k p o l) =
      ((o.a^32/4^8:ℝ):ℂ) * ∑ s : Pick l, read k p o (centerSite o.sides s) univ := by
  let G (s : Pick l) (U : Field o.sides) :=
    ∏ v : Vertex, localQ o.a (beta 1 o.a) k p (windowSite s v) U
  have z (s : Pick l) : Continuous (G s) := by
    unfold G
    exact continuous_finsetProd _ fun _ _ => ((Y_continuous ..).sub continuous_const).div_const _
  have b (U : Field o.sides) :
      boxWord k p o l U = ((o.a^32/4^8:ℝ):ℂ) * ∑ s : Pick l, G s U := by
    simp only [G,boxWord,bare_factor o k p,prod_mul_distrib,prod_const,card_univ,vertex_count,
      div_pow,← pow_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,Finset.mul_sum]
  rw [funext b,expect_factor,← sum_mean_on (beta 1 o.a) k _ G z]
  simp only [G,window_read]


theorem boxMean_bounds (k : ℤ) (p : Label) (h : WindowFits o l) :
    o.a^32/4^8 * ‖test k p o‖ ≤ boxMean k p o l ∧
    boxMean k p o l ≤ o.a^32/4^8 * ‖read k p o (innerSite o.sides l) univ‖ := by
  have r : 0 < (l:ℝ)^6 := pow_pos (Nat.cast_pos.mpr (by have := h.1; omega)) _
  have c : 0 ≤ o.a^32/4^8 := by positivity
  have u (a : ℝ) : ∑ _s : Pick l, a = a*l^6 := by
    rw [sum_const,card_univ,picks_count,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  rw [boxMean,boxWord_eq,Complex.re_ofReal_mul,Complex.re_sum,
    le_div_iff₀ r,div_le_iff₀ r,mul_assoc,mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ c
    rw [← u]
    exact sum_le_sum (fun s _ => (window_comparison k p h s).1)
  apply mul_le_mul_of_nonneg_left _ c
  rw [← u]
  exact sum_le_sum (fun s _ => (window_comparison k p h s).2)

def slots (o : Mesh 1) := (o.sides 0).val / 32

lemma slots_fit (r : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), WindowFits (smallCube ρ a) (slots (smallCube ρ a)) := by
  have z : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  filter_upwards [(reciprocal_limit z (cube_limit r) 0).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with a h
  have b := ((smallCube ρ a).sides 0).pos
  have d : 0 < (((smallCube ρ a).sides 0).val:ℝ) := Nat.cast_pos.mpr b
  change 1 / (((smallCube ρ a).sides 0).val:ℝ) < 1/64 at h
  field_simp at h
  norm_cast at h
  change (64 : ℕ) < ((smallCube ρ a).sides 0).val at h
  constructor
  · unfold slots
    omega
  intro j
  exact ⟨2*(⌊ρ/a⌋₊+1)+8, by change 4*(⌊ρ/a⌋₊+1)+18 = _; omega,rfl⟩

lemma inner_limit (r : 0 < ρ) (i : Axis) :
    Tendsto (fun a => ((innerSite (smallCube ρ a).sides (slots (smallCube ρ a)) i).val:ℝ) /
      ((smallCube ρ a).sides i).val) (𝓝[>] (0:ℝ)) (𝓝 (1/16)) := by
  have z : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  have g := (tendsto_const_nhds (x:=(1:ℝ)/16)).sub
    ((reciprocal_limit z (cube_limit r) i).const_mul 2)
  rw [mul_zero,sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [slots_fit r] with a h
  · obtain ⟨_,_,e⟩ := h.2 i
    have b : 0 < (((smallCube ρ a).sides i).val:ℝ) :=
      Nat.cast_pos.mpr ((smallCube ρ a).sides i).pos
    unfold innerSite
    rw [ZMod.val_natCast_of_lt (by have := h.1; omega)]
    field_simp
    rw [sub_le_iff_le_add]
    norm_cast
    omega
  obtain ⟨_,_,e⟩ := h.2 i
  have b : 0 < (((smallCube ρ a).sides i).val:ℝ) :=
    Nat.cast_pos.mpr ((smallCube ρ a).sides i).pos
  unfold innerSite
  rw [ZMod.val_natCast_of_lt (by have := h.1; omega)]
  field_simp
  norm_cast
  omega


def windows (k : ℤ) (o : Mesh 1) :=
  boxMean k (Cyclic.diag 0) o (slots o) + boxMean k mixed01 o (slots o)

def WindowBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    windows k (smallCube (1/(q:ℝ)) a) ≤ C * a^32

lemma window_lower (k : ℤ) (r : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), total k (smallCube ρ a) ≤ windows k (smallCube ρ a) := by
  filter_upwards [slots_fit r,seed_spacing] with a h e
  have g := add_le_add (boxMean_bounds k (Cyclic.diag 0) h).1 (boxMean_bounds k mixed01 h).1
  have b : (smallCube ρ a).a = a := e
  rw [b,← mul_add] at g
  rw [total_eq k _ _ e]
  exact g

lemma window_upper (b : Bounds k) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), windows k (smallCube ρ a) ≤ C * a^32 := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  let w := smallCube ρ
  let z := fun a => innerSite (w a).sides (slots (w a))
  have g (p : Label) := vertex_cap b h p (d:=fun _ => 1/16)
    (fun _ => by norm_num) z (cube_limit r) (inner_limit r)
  obtain ⟨A,u⟩ := g (Cyclic.diag 0)
  obtain ⟨B,v⟩ := g mixed01
  refine ⟨(A+B)/4^8,?_⟩
  filter_upwards [slots_fit r,seed_spacing,u,v] with a t e l m
  have q := add_le_add (boxMean_bounds k (Cyclic.diag 0) t).2 (boxMean_bounds k mixed01 t).2
  have f : (smallCube ρ a).a = a := e
  rw [f,← mul_add] at q
  exact q.trans ((mul_le_mul_of_nonneg_left (add_le_add l m)
    (by positivity : (0:ℝ) ≤ a^32/4^8)).trans_eq (by ring))

theorem windows_iff_bounds (k : ℤ) (p : 0 < δ) : WindowBound k δ ↔ Bounds k := by
  constructor
  · intro w
    apply (schedule_iff_bounds _ p).mp
    apply (clover_iff_cubes _ _).mp
    refine (w.and_eventually (eventually_gt_atTop 0)).mono fun q g => ?_
    obtain ⟨⟨C,c⟩,h⟩ := g
    refine ⟨C,?_⟩
    filter_upwards [c,(window_lower k (show 0 < 1/(q:ℝ) by positivity)).filter_mono
      (show schedule δ ≤ 𝓝[>] (0:ℝ) from inf_le_left)] with a t e
    exact e.trans t
  intro b
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q z
  obtain ⟨C,c⟩ := window_upper b (show 0 < 1/(q:ℝ) by positivity)
  exact ⟨C,c.filter_mono inf_le_left⟩

theorem window_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ WindowBound k.natAbs δ := by
  rw [physical_of_bounds,windows_iff_bounds _ p]

theorem window_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ WindowBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f p,windows_iff_bounds _ p]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
