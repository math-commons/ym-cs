import MobileTerminal

/-!
# Single-cutoff criterion for recovering the local field

The cumulative charge is signed. The sufficient comparison of two
neighbouring resolutions needs only an upper bound on each increment.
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → observedLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {l : ℕ+} {τ a B F V : ℝ} {p : Label} {I : Laws N}


def scoreAt (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (n j : ℕ) :=
  (readingAt l τ k (Cyclic.diag 0) F n j + readingAt l τ k mixed01 F n j).re

def increment (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (n j : ℕ) :=
  scoreAt l τ k F n (j+1) - scoreAt l τ k F n j

def Recovery (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
    ∑ j ∈ range n, increment l τ k F n j ≤ C

def SummableRecovery (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ᶠ B : ℝ in atTop, ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val), ∀ j < n, increment l τ k F n j ≤ e j

lemma SummableRecovery.recover (h : SummableRecovery l τ k) : Recovery l τ k := by
  refine h.mono fun B y => ?_
  obtain ⟨e,x,s,v⟩ := y
  refine ⟨∑' j, e j,?_⟩
  filter_upwards [v] with n g F f
  exact (sum_le_sum (fun j a => g F f j (mem_range.mp a))).trans
    (s.sum_le_tsum _ (fun j _ => x j))

lemma tower_seed (hl : 1 < l.val) (b : 0 < B) :
    ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      (meshFor (bareSpacing l n F)).a = bareSpacing l n F := by
  have v : Tendsto (fun n => bareSpacing l n B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < l.val by exact_mod_cast hl)).const_mul_atTop b)
  filter_upwards [v.eventually (gt_mem_nhds referenceSeed.pos)] with n t F f
  have y := b.trans_le f.1
  have a : 0 < bareSpacing l n F := by unfold bareSpacing; positivity
  have u : bareSpacing l n F ≤ referenceSeed.a :=
    (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (4:ℝ)) (by positivity)
      (mul_le_mul_of_nonneg_right f.1 (by positivity : 0 ≤ (l.val:ℝ)^n))).trans t.le
  simp only [meshFor,dif_pos (show 0 < bareSpacing l n F ∧ bareSpacing l n F ≤ referenceSeed.a
    from ⟨a,u⟩)]

lemma increment_sum (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ)
    (f : 0 < F) (s : (meshFor (bareSpacing l n F)).a = bareSpacing l n F) :
    ∑ j ∈ range n, increment l τ k F n j =
      ‖test k (Cyclic.diag 0) (towerCube l n F)‖ + ‖test k mixed01 (towerCube l n F)‖ -
        scoreAt l τ k F n 0 := by
  unfold increment
  rw [sum_range_sub]
  congr 1
  unfold scoreAt
  rw [last_reading l τ k _ n f s,last_reading l τ k _ n f s,Complex.add_re]
  have g (p : Label) : (test k p (towerCube l n F)).re = ‖test k p (towerCube l n F)‖ :=
    congrArg Complex.re (test_real k p _ _)
  rw [g,g]

theorem terminal_score (g : ObservedTheory l τ k V) (v : 0 < V) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      |scoreAt l τ k F n 0| ≤ C := by
  filter_upwards [first_reading g v (Cyclic.diag 0),first_reading g v mixed01] with B e d
  obtain ⟨C,c⟩ := e
  obtain ⟨D,b⟩ := d
  refine ⟨C+D,?_⟩
  filter_upwards [c,b] with n x y F f
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans (add_le_add (x F f) (y F f)))

theorem recovery_iff_tower (g : ObservedTheory l τ k V) (v : 0 < V) (hl : 1 < l.val) :
    Recovery l τ k ↔ TowerTest k l := by
  have a := (terminal_score g v).and (eventually_gt_atTop (0:ℝ))
  constructor
  · intro h
    refine (h.and_eventually a).mono fun B z => ?_
    obtain ⟨⟨C,c⟩,⟨D,d⟩,b⟩ := z
    refine ⟨C+D,?_⟩
    filter_upwards [c,d,tower_seed hl b] with n u w j F f
    have e := u F f
    rw [increment_sum l τ k n (b.trans_le f.1) (j F f)] at e
    have y := (le_abs_self _).trans (w F f)
    have r := norm_nonneg (test k (Cyclic.diag 0) (towerCube l n F))
    have t := norm_nonneg (test k mixed01 (towerCube l n F))
    constructor <;> linarith only [e,y,r,t]
  · intro h
    refine (h.and_eventually a).mono fun B z => ?_
    obtain ⟨⟨C,c⟩,⟨D,d⟩,b⟩ := z
    refine ⟨C+C+D,?_⟩
    filter_upwards [c,d,tower_seed hl b] with n u w j F f
    rw [increment_sum l τ k n (b.trans_le f.1) (j F f)]
    have y := (neg_le_abs _).trans (w F f)
    linarith only [(u F f).1,(u F f).2,y]

theorem actual_recovery (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, PhysicalCompact k ↔ Recovery l τ k.natAbs := by
  obtain ⟨L,r⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l o hl e k
  obtain ⟨V,v,g⟩ := r l o hl e k.natAbs
  rw [tower_compactness k o (by omega),recovery_iff_tower g v (by omega)]

theorem recovery_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ {g R δ : ℝ}, 0 < g → 0 < R → ∀ {D : ∀ n, Set (Locations n)}
        {B : Set Period}, BoxList B → SampleLists D → 0 < δ →
        (FixedTorusLimit g k R ↔ Recovery l τ k.natAbs ∧ ScheduledLimits k.natAbs δ B D) := by
  obtain ⟨L,r⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l o hl e k g R δ u w D B b f p
  obtain ⟨V,v,x⟩ := r l o hl e k.natAbs
  rw [tower_construction k o (by omega) u w b f p,recovery_iff_tower x v (by omega)]

#print axioms SummableRecovery.recover
#print axioms tower_seed
#print axioms increment_sum
#print axioms terminal_score
#print axioms recovery_iff_tower
#print axioms actual_recovery
#print axioms recovery_construction

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
