import LoopTimeBathEstimate
/-!
# Growing thermal cubes on a common diagonal, with arbitrary spatial contours
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable {I J : Type} {f : Filter I} {g : Filter J} {L : I → ℕ} {W : I → Mesh 1}

/-- One common diagonal controls every choice of contours. -/
structure Prepared (f : Filter I) (l : ℕ) (μ : ℝ) (L : I → ℕ) (W : I → Mesh 1) : Prop where
  larger : Tendsto L f atTop
  finer : Tendsto (fun j => (W j).a) f (𝓝 0)
  cost : ∃ B, ∀ᶠ j in f, timeWeight μ (L j) * bill l (L j) (W j) ≤ B

abbrev Choices (L : I → ℕ) (W : I → Mesh 1) := ∀ j : I, ℕ → Spatial (cube (W j) (L j))

def series (L : I → ℕ) (W : I → Mesh 1) (C : Choices L W) : Grid I where
  box j := cube (W j) (L j)
  mesh j := (W j).a
  beta j := beta 1 (W j).a
  loops j := C j

lemma Prepared.along (a : Prepared f l μ L W) {φ : J → I} (e : Tendsto φ g f) :
    Prepared g l μ (L ∘ φ) (W ∘ φ) := by
  obtain ⟨B,h⟩ := a.cost
  exact ⟨a.larger.comp e,a.finer.comp e,⟨B,e.eventually h⟩⟩

lemma step_limit (h : Tendsto (fun j => (W j).a) f (𝓝 0)) :
    Tendsto (fun j => (W j).a * (step (W j):ℝ)) f (𝓝 1) := by
  have a := (Orbit.ticks_limit (G:=Filter.map W f)
    (show Tendsto Mesh.a (Filter.map W f) (𝓝 0) from tendsto_map'_iff.mpr h)
    (by norm_num : (0:ℝ)<1/3)).comp (tendsto_map (f:=W) (x:=f))
  have t := a.mul_const 3
  norm_num at t
  refine t.congr fun j => ?_
  simp [step,BoxControl.unit,mul_assoc]

variable (a : Prepared f l μ L W)

lemma Prepared.clock (a : Prepared f l μ L W) (C : Choices L W) :
    (series L W C).At f (step ∘ W) 1 := step_limit a.finer

lemma Prepared.duration (a : Prepared f l μ L W) :
    Tendsto (fun j => (W j).a * ((L j:ℝ)*step (W j))) f atTop := by
  have h : Tendsto (fun j => (L j:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp a.larger
  have u := (step_limit a.finer).pos_mul_atTop (by norm_num : (0:ℝ)<1) h
  exact u.congr fun j => by ring

lemma Prepared.beta_limit (a : Prepared f l μ L W) :
    Tendsto (fun j => beta 1 (W j).a) f atTop := by
  have t : Tendsto (fun j => (W j).a) f (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨a.finer,Eventually.of_forall fun j => (W j).pos⟩
  simpa only [beta,mul_one,div_eq_mul_inv,Function.comp_apply] using
    (tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop (by norm_num : (0:ℝ)<4)

theorem Prepared.grows (a : Prepared f l μ L W) (C : Choices L W) :
    (series L W C).Grows f := by
  refine ⟨Eventually.of_forall fun j => cube_even _ _,
    a.beta_limit.eventually (eventually_ge_atTop _),Eventually.of_forall fun j => (W j).pos,
    a.finer,tendsto_atTop_mono (fun j => ?_) a.duration⟩
  change _ ≤ (W j).a * ((cube (W j) (L j) 2).val:ℝ)
  have h := period_count (W j) (L j)
  have s : (L j:ℤ)*step (W j) ≤ (↑(cube (W j) (L j) 2).val:ℤ) := by
    rw [h]
    exact mul_le_mul_of_nonneg_right (by omega) (by unfold step;positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s) (W j).pos.le

end Bath

#print axioms Bath.Prepared.along
#print axioms Bath.step_limit
#print axioms Bath.Prepared.clock
#print axioms Bath.Prepared.duration
#print axioms Bath.Prepared.beta_limit
#print axioms Bath.Prepared.grows

end YMCS.Torus.WilsonLoop.Time
