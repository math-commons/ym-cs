import JointRoom

/-!
# A single history with observation depth moving from zero to the bare grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}


/-- The input has depth u.2 and bare inverse coupling u.1 times l^u.2.
Read j levels above the output mesh M. Only j ≤ u.2 is used. -/
def stage (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) :=
  outputWord l τ k (meshSteps l j M) A P (rephase l j u)

def changeAt (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) :=
  stage l τ k M A P u (j+1) - stage l τ k M A P u j

def totalChange (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) :=
  ∑ j ∈ range u.2, changeAt l τ k M A P u j

lemma same_periods (l : ℕ+) (F : ℝ) (M : Shape) (j : ℕ) :
    periods (meshSteps l j M) (F*l.val^j) = periods M F := by
  funext i
  change 4/(F*l.val^j)*(↑((M i).val*l.val^j):ℝ) = 4/F*(M i).val
  simp only [Nat.cast_mul,Nat.cast_pow]
  field_simp

lemma fixed_stage (g : ObservedTheory l τ k V) (v : 0 < V)
    (p : 0 < F) (y : ∀ i, periods M F i < min 1 V)
    (A : Locations n) (P : Fin n → Label) (j : ℕ) :
    ∃ z, Tendsto (fun u => stage l τ k M A P u j) (band F) (𝓝 z) := by
  have w : Inside V (meshSteps l j M) (F*l.val^j) := by
    apply room v (by positivity)
    rw [same_periods]
    exact y
  obtain ⟨z,t⟩ := centered_output g w A P
  exact ⟨z,t.comp (rephase_limit l F j)⟩

lemma bare_stage (a : 1 < l.val) (p : 0 < F)
    (g : ∀ i, 2 ≤ (M i).val) (τ : ℝ) (k : ℤ) (A : Locations n) (P : Fin n → Label) :
    ∀ᶠ u in band F, stage l τ k M A P u u.2 = gridRead l k P A g u := by
  filter_upwards [grid_spacing a p g] with u x
  have y : beta 1 (gridMesh l g u).a = u.1*l.val^u.2 := by
    rw [x,beta,mul_one,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)]
  have d := raw_word k (gridMesh l g u) A P
  rw [y] at d
  simp only [stage,outputWord,rephase,Nat.sub_self,outputLaw]
  exact d

lemma total_eq (a : 1 < l.val) (p : 0 < F) (g : ∀ i, 2 ≤ (M i).val)
    (τ : ℝ) (k : ℤ) (A : Locations n) (P : Fin n → Label) :
    totalChange l τ k M A P =ᶠ[band F]
      fun u => gridRead l k P A g u - stage l τ k M A P u 0 := by
  filter_upwards [bare_stage a p g τ k A P] with u x
  simp only [totalChange,changeAt,sum_range_sub,x]

def ChangesConverge (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ z, Tendsto (totalChange l τ k M A P) (band F) (𝓝 z)

theorem changes_iff_grid (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (p : 0 < F) (y : ∀ i, periods M F i < min 1 V)
    (b : ∀ i, 2 ≤ (M i).val) (A : Locations n) (P : Fin n → Label) :
    ChangesConverge l τ k M A P F ↔ GridValue l k P A b F := by
  obtain ⟨z,t⟩ := fixed_stage g v p y A P 0
  have w := total_eq a p b τ k A P
  constructor
  · rintro ⟨c,m⟩
    refine ⟨c+z,(m.add t).congr' ?_⟩
    filter_upwards [w] with u x
    rw [x,sub_add_cancel]
  rintro ⟨c,m⟩
  exact ⟨c-z,(m.sub t).congr' w.symm⟩

def ChangeTests (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧
    ∀ M : Shape, (∀ i, 2 ≤ (M i).val) → ∀ F : ℝ, 0 < F →
      (∀ i, periods M F i < b) → ∀ A : Locations n,
      (periods M F,A) ∈ separated n → ChangesConverge l τ k M A P F

lemma change_iff_small (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val) :
    ChangeTests l τ k ↔ SmallGrids l k := by
  constructor
  · intro c n r P
    obtain ⟨b,d,y⟩ := c n r P
    refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
    intro M u F f h A z
    exact (changes_iff_grid g v a f (fun i => (lt_min_iff.mp (h i)).2) u A P).mp
      (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z)
  intro c n r P
  obtain ⟨b,d,y⟩ := c n r P
  refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
  intro M u F f h A z
  exact (changes_iff_grid g v a f (fun i => (lt_min_iff.mp (h i)).2) u A P).mpr
    (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z)

theorem change_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ {g R : ℝ}, 0 < g → 0 < R →
      (FixedTorusLimit g k R ↔ ChangeTests l τ k.natAbs ∧ ChangeTests m τ k.natAbs) := by
  obtain ⟨L,u⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l m o w a b e f r k g R p q
  obtain ⟨_,c,y⟩ := u l o a e k.natAbs
  obtain ⟨_,d,z⟩ := u m w b f k.natAbs
  rw [change_iff_small y c (by omega),change_iff_small z d (by omega),
    compatible_construction k p q (by omega) o (by omega) r]

#print axioms same_periods
#print axioms fixed_stage
#print axioms bare_stage
#print axioms total_eq
#print axioms changes_iff_grid
#print axioms change_iff_small
#print axioms change_construction

end YMCS.Marked.XJ.Match.Compatible
