import CrossList

/-!
# A scale comparison with only two configurations

Use a common pair of configurations for all eight vertices. The
regularizing term is the natural size of the desired bound and is
identical on the two cubes being compared.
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


variable {δ ρ : ℝ} {k : ℤ} {q : ℕ}

def floorTerm (a : ℝ) := (meshFor a).a^32 / 4^8

def pairCube (k : ℤ) (ρ a : ℝ) :=
  let o := smallCube ρ a
  floorTerm a + (twinRead k (Cyclic.diag 0) o (endpoint o) +
    twinRead k mixed01 o (endpoint o)).re

lemma floorTerm_pos (a : ℝ) : 0 < floorTerm a := by
  have := (meshFor a).pos
  unfold floorTerm
  positivity

theorem pairCube_compare (k : ℤ) (ρ a : ℝ) :
    floorTerm a * cubeSize k ρ a ≤ pairCube k ρ a ∧
    pairCube k ρ a ≤ 256 * (floorTerm a * cubeSize k ρ a) := by
  let o := smallCube ρ a
  have h : Interior (endpoint o) := endpoint_interior _ _
  have e (p : Label) : floorTerm a * ‖test k p o‖ ≤ (twinRead k p o (endpoint o)).re ∧
      (twinRead k p o (endpoint o)).re ≤ 256 * (floorTerm a * ‖test k p o‖) :=
    twin_comparison k p o _ h
  have f : floorTerm a ≤ 256 * floorTerm a :=
    le_mul_of_one_le_left (floorTerm_pos a).le (by norm_num)
  dsimp only [pairCube,cubeSize,Complex.add_re]
  rw [add_assoc (1:ℝ),mul_add,mul_one,mul_add,mul_add (256:ℝ),mul_add (256:ℝ)]
  exact ⟨add_le_add le_rfl (add_le_add (e _).1 (e _).1),
    add_le_add f (add_le_add (e _).2 (e _).2)⟩

lemma pairCube_pos (k : ℤ) (ρ a : ℝ) : 0 < pairCube k ρ a :=
  (mul_pos (floorTerm_pos a) (zero_lt_one.trans_le (cubeSize_one ..))).trans_le
    (pairCube_compare k ρ a).1

def RelativeTwins (k : ℤ) (δ ρ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    pairCube k (1/(q:ℝ)) a ≤ C * pairCube k ρ a

theorem relative_twins_iff (k : ℤ) (δ ρ : ℝ) :
    RelativeTwins k δ ρ ↔ RelativeCubes k δ ρ := by
  constructor
  · intro b
    refine b.mono fun q y => ?_
    obtain ⟨C,c⟩ := y
    refine ⟨|C| * 256,?_⟩
    filter_upwards [c] with a e
    apply le_of_mul_le_mul_left _ (floorTerm_pos a)
    refine (pairCube_compare k (1/(q:ℝ)) a).1.trans (e.trans ?_)
    exact (mul_le_mul (le_abs_self C) (pairCube_compare k ρ a).2
      (pairCube_pos ..).le (abs_nonneg _)).trans_eq (by ring)
  intro b
  refine b.mono fun q y => ?_
  obtain ⟨C,c⟩ := y
  refine ⟨256*|C|,?_⟩
  filter_upwards [c] with a e
  have d := (pairCube_compare k (1/(q:ℝ)) a).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (floorTerm_pos a).le) (by norm_num))
  rw [mul_left_comm (floorTerm a) C,← mul_assoc] at d
  exact d.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num))
    (pairCube_compare k ρ a).1 (mul_nonneg (floorTerm_pos _).le
      (zero_le_one.trans (cubeSize_one ..))) (by positivity))


theorem ratio_criterion (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    Bounds k ↔ FixedPairs k δ ∧ RelativeTwins k δ (1/(q:ℝ)) := by
  rw [relative_twins_iff,fixed_criterion k p m]

theorem ratio_compactness (k : ℤ) (p : 0 < δ) (m : 0 < q) :
    PhysicalCompact k ↔ FixedPairs k.natAbs δ ∧ RelativeTwins k.natAbs δ (1/(q:ℝ)) := by
  rw [physical_of_bounds,ratio_criterion _ p m]

theorem ratio_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ) (m : 0 < q) :
    FixedTorusLimit g k R ↔ (FixedPairs k.natAbs δ ∧ RelativeTwins k.natAbs δ (1/(q:ℝ))) ∧
      ThreeLimits k.natAbs δ B D := by
  rw [mean_free_construction k u v b d p,← twin_compactness k p,ratio_compactness _ p m]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
