import LoopTimeTileCubes
/-!
# Growing boxes and vanishing edits at the actual iterated continuum filter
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

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
open Bath InfiniteBox Rigid
open BoxControl (fine)
variable {C : Bath.Family} {x : ℝ} {u v : Index → ℕ}

lemma growth (C : Bath.Family) : (experiment C).Grows tower := by
  have h := BoxControl.shrinks.comp second
  have y := (cubes 0).escapes.comp second
  refine ⟨Eventually.of_forall fun _ => cube_even _ _,y.eventually (eventually_ge_atTop 1),
    Eventually.of_forall fun i => i.2.pos,h,?_⟩
  have a : Tendsto (fun i : Index => (i.1:ℝ)) tower atTop :=
    tendsto_natCast_atTop_atTop.comp Bath.first
  have p := (step_limit (W:=Prod.snd) h).pos_mul_atTop (by norm_num : (0:ℝ)<1) a
  refine tendsto_atTop_mono (fun i => ?_) p
  change i.2.a * (Bath.step i.2:ℝ) * i.1 ≤ i.2.a * ((Bath.cube i.2 i.1 2).val:ℝ)
  rw [mul_assoc,mul_comm (Bath.step i.2:ℝ)]
  have z : (i.1:ℤ)*Bath.step i.2 ≤ (↑(Bath.cube i.2 i.1 2).val:ℤ) := by
    rw [period_count]
    exact mul_le_mul_of_nonneg_right (by omega) (by unfold Bath.step;positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) i.2.pos.le

def Economical (u v : Index → ℕ) :=
  ∀ᶠ n in atTop, Tendsto (fun w : Mesh 1 => (u (n,w):ℝ) * v (n,w) / beta 1 w.a) fine (𝓝 0)

theorem on_tower (C : Bath.Family) (l : ℕ) (w : Tape ℝ)
    (F : ∀ i, Plane.Links ((experiment C).box i) → ℂ)
    (h : ∀ᶠ i in tower, Covered (F i) (u i) (v i)) (s : Economical u v) :
    Tendsto (fun i => observable ((experiment C).beta i) l (F i)
      (Model.spectators (experiment C) w i)) tower (𝓝 0) := by
  obtain ⟨x,p,q,r⟩ := apart w
  have k := clearance (growth C) (scale C) p r
  refine iter_limit (v:=fun _ => 0) ?_ tendsto_const_nhds
  filter_upwards [s,eventually_curry_iff.mp k,eventually_curry_iff.mp h] with n a b z
  exact fixed (cubes n) l p (show x < 6*(n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (fun m => F (n,m)) (fun m => Model.spectators (experiment C) w (n,m))
    b z a

end Tile

#print axioms Tile.growth
#print axioms Tile.on_tower

end YMCS.Torus.WilsonLoop.Time
