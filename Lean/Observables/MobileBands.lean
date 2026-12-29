import MobileCube

/-!
# Compactness on a single sequence of compatible shapes

One odd dilation and a base cube of 22 sites per side suffice.
The final inverse coupling ranges over one multiplicative interval.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {R : α → ℝ}

variable {l : ℕ+} {a B F : ℝ}

def tiles (l : ℕ+) (n : ℕ) := 11*((l.val^n-1)/2)
def bareSpacing (l : ℕ+) (n : ℕ) (F : ℝ) := 4/(F*l.val^n)
def towerCube (l : ℕ+) (n : ℕ) (F : ℝ) :=
  resized (meshFor (bareSpacing l n F)) (tiles l n+1)

lemma tile_count (o : Odd l.val) (n : ℕ) :
    4*(tiles l n+1)+18 = 22*l.val^n := by
  obtain ⟨u,h⟩ := (show Odd (l.val^n) from o.pow)
  unfold tiles
  omega

lemma tower_count (o : Odd l.val) (n : ℕ) (F : ℝ) (j : Axis) :
    ((towerCube l n F).sides j).val = 22*l.val^n := tile_count o n

lemma spacing_identity (l : ℕ+) (n : ℕ) (h : 0 < F) :
    bareSpacing l n F * (l.val:ℝ)^n = 4/F := by
  unfold bareSpacing
  field_simp

lemma tower_radius (o : Odd l.val) (n : ℕ) (h : 0 < F) :
    let a := bareSpacing l n F
    a*((tiles l n:ℝ)+1/2) = 22/F - 5*a := by
  have g : (4:ℝ)*((tiles l n:ℝ)+1)+18 = 22*(l.val:ℝ)^n := by
    exact_mod_cast tile_count o n
  dsimp only
  linarith only [congrArg (fun x => bareSpacing l n F * x) g,spacing_identity l n h,
    show (22:ℝ)/F = 22/4*(4/F) by ring]

lemma tower_exact (l : ℕ+) (n : ℕ) (h : 0 < F) :
    let a := bareSpacing l n F
    smallCube (a*((tiles l n:ℝ)+1/2)) a = towerCube l n F := by
  have e : 0 < bareSpacing l n F := by unfold bareSpacing; positivity
  have r : ⌊(tiles l n:ℝ)+1/2⌋₊ = tiles l n :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩
  dsimp only [smallCube,towerCube]
  rw [mul_div_cancel_left₀ _ e.ne',r]

lemma factor_spacing (hl : 1 < l.val) (b : 0 < B) (d : ℕ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ n : ℕ, d ≤ n ∧ ∃ F ∈ Set.Icc B (B*l.val),
      a = bareSpacing l n F := by
  have h : (1:ℝ) < l.val := by exact_mod_cast hl
  have v : Tendsto (fun a : ℝ => (4/a)/B) (𝓝[>] 0) atTop :=
    by simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ) < 4)).atTop_mul_const (inv_pos.mpr b)
  filter_upwards [v.eventually (eventually_ge_atTop ((l.val:ℝ)^d)),
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a x y
  have p : 0 < a := y
  obtain ⟨n,u,w⟩ := exists_nat_pow_near ((one_le_pow₀ h.le).trans x) h
  have dn := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h).mp (x.trans_lt w))
  let F := (4/a)/(l.val:ℝ)^n
  have g : B ≤ F := (le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ b).mp u)
  refine ⟨n,dn,F,⟨g,?_⟩,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    have t := (div_lt_iff₀ b).mp w
    rw [pow_succ] at t
    linarith only [t]
  · unfold bareSpacing F
    field_simp

def TowerTest (k : ℤ) (l : ℕ+) :=
  ∃ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
    ‖test k (Cyclic.diag 0) (towerCube l n F)‖ ≤ C ∧
    ‖test k mixed01 (towerCube l n F)‖ ≤ C

theorem TowerTest.floating (o : Odd l.val) (hl : 1 < l.val)
    (h : TowerTest k l) : FloatingCubes k := by
  intro δ p
  obtain ⟨B,⟨C,t⟩,b⟩ := (h.and_eventually (eventually_gt_atTop (22/δ))).exists
  have q := lt_trans (by positivity : 0 < 22/δ) b
  obtain ⟨d,r⟩ := eventually_atTop.1 t
  let y := 11/(B*l.val)
  have u : 0 < y := by unfold y; positivity
  refine ⟨y,C,u,?_⟩
  have z : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [factor_spacing hl q d,z.eventually (gt_mem_nhds
    (show 0 < y/5 by positivity))] with a w e
  obtain ⟨n,j,F,f,rfl⟩ := w
  have i := q.trans_le f.1
  refine ⟨bareSpacing l n F*((tiles l n:ℝ)+1/2),?_,?_⟩
  · rw [tower_radius o n i]
    have g : 22/(B*l.val) ≤ 22/F := div_le_div_of_nonneg_left (by norm_num) i f.2
    have v : 22/F ≤ 22/B := div_le_div_of_nonneg_left (by norm_num) q f.1
    have m := (div_lt_iff₀' p).mp b
    have y₁ : 22/B < δ := (div_lt_iff₀ q).mpr (by linarith)
    have y₂ : 22/(B*l.val) = 2*y := by unfold y; ring
    have y₃ : 0 < bareSpacing l n F := by unfold bareSpacing; positivity
    constructor <;> linarith
  · rw [tower_exact l n i]
    exact r n j F f

lemma tower_band_cap (o : Odd l.val) (hl : 1 < l.val)
    (h : Bounds k) (b : 0 < B) (p : Label) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val), ‖test k p (towerCube l n F)‖ ≤ C := by
  let Z := ℕ × (Set.Icc B (B*l.val) : Set ℝ)
  let f : Z → ℝ := fun i => i.2.val
  let a : Z → ℝ := fun i => bareSpacing l i.1 (f i)
  let W : Filter Z := comap Prod.fst atTop
  have g : Capped W (fun i => test k p (towerCube l i.1 (f i))) := by
    apply cap_ultra
    intro U u
    have v : Tendsto (fun i : Z => i.1) (U : Filter Z) atTop := tendsto_iff_comap.mpr u
    have m : (Ultrafilter.map f U : Filter ℝ) ≤ 𝓟 (Set.Icc B (B*l.val)) :=
      le_principal_iff.mpr (show ∀ᶠ i in (U : Filter Z), f i ∈ Set.Icc B (B*l.val) from
        Eventually.of_forall fun i => i.2.property)
    obtain ⟨F,y,j⟩ := isCompact_Icc.ultrafilter_le_nhds _ m
    have ft : Tendsto f (U : Filter Z) (𝓝 F) := j
    have pos := b.trans_le y.1
    have e : Tendsto a (U : Filter Z) (𝓝 0) := by
      have r := (tendsto_pow_atTop_atTop_of_one_lt
        (show (1:ℝ) < l.val by exact_mod_cast hl)).comp v
      exact tendsto_const_nhds.div_atTop (ft.pos_mul_atTop pos r)
    have q : ∀ᶠ i in (U : Filter Z), (meshFor (a i)).a = a i := by
      apply (tendsto_nhdsWithin_iff.mpr ⟨e,?_⟩ : Tendsto a (U : Filter Z) (𝓝[>] 0)).eventually
        seed_spacing
      filter_upwards with i
      have x : 0 < f i := b.trans_le i.2.property.1
      change 0 < a i
      unfold a bareSpacing
      positivity
    have z : Tendsto (fun i => (meshFor (a i)).a) (U : Filter Z) (𝓝 0) :=
      e.congr' (q.mono fun _ h => h.symm)
    refine resized_cap h (show 0 < 22/F by positivity) p
      (w := fun i => meshFor (a i)) (d := fun i => tiles l i.1+1) z ?_
    have r := ((tendsto_const_nhds (x := (22:ℝ))).div ft pos.ne').sub (e.mul_const (9/2))
    rw [zero_mul,sub_zero] at r
    refine r.congr' ?_
    filter_upwards [q] with i c
    rw [c,Nat.cast_add,Nat.cast_one]
    have x : 0 < f i := b.trans_le i.2.property.1
    have w := tower_radius o i.1 x
    change 22 / f i - a i * (9/2) = _
    change a i * ((tiles l i.1:ℝ)+1/2) = 22 / f i - 5*a i at w
    linarith only [w]
  obtain ⟨C,t⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [eventually_comap.mp t] with n y F j
  exact y (n,⟨F,j⟩) rfl

theorem tower_iff (k : ℤ) (o : Odd l.val) (hl : 1 < l.val) :
    TowerTest k l ↔ Bounds k := by
  refine ⟨fun h => (h.floating o hl).bounds,?_⟩
  intro h
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B b
  obtain ⟨C,c⟩ := tower_band_cap o hl h b (Cyclic.diag 0)
  obtain ⟨D,d⟩ := tower_band_cap o hl h b mixed01
  refine ⟨max C D,?_⟩
  filter_upwards [c,d] with n g j F i
  exact ⟨le_max_of_le_left (g F i),le_max_of_le_right (j F i)⟩

theorem tower_compactness (k : ℤ) (o : Odd l.val) (hl : 1 < l.val) :
    PhysicalCompact k ↔ TowerTest k.natAbs l := by
  rw [physical_of_bounds,tower_iff _ o hl]

theorem tower_construction (k : ℤ) (o : Odd l.val) (hl : 1 < l.val)
    {g R δ : ℝ} (u : 0 < g) (v : 0 < R) {D : ∀ n, Set (Locations n)} {B : Set Period}
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ TowerTest k.natAbs l ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f p,tower_iff _ o hl]

#print axioms tile_count
#print axioms tower_count
#print axioms spacing_identity
#print axioms tower_radius
#print axioms tower_exact
#print axioms factor_spacing
#print axioms TowerTest.floating
#print axioms tower_band_cap
#print axioms tower_iff
#print axioms tower_compactness
#print axioms tower_construction

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
