import TileOrder
import TreeLower
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

namespace Tile
variable {x y : Tile M}

variable {f : SU → ℝ}

def value (f : SU → ℝ) (x : Tile M) (U : Field M) :=
  f (face U (base x) (i x) (j x))

lemma express (f : SU → ℝ) (x : Tile M) (U : Field M) :
    value f x U = f (U (base x, i x) * U (key x) *
      (U (Torus.step (base x) (j x),i x))⁻¹ * (U (base x,j x))⁻¹) := by
  rw [value,face,step,key]

lemma value_meas (k : Weight f) (x : Tile M) : Measurable (value f x) := by
  have h : Continuous (fun U : Field M => face U (base x) (i x) (j x)) := by
    unfold face
    fun_prop
  exact k.measurable.comp h.measurable

lemma value_leave (a : Wide M) (f : SU → ℝ) (n : y ≠ x) (r : priority y ≤ priority x)
    (z : SU) (U : Field M) : value f y (hit (key x) z U) = value f y U := by
  have u : (base y,i y) ≠ key x := fun e =>
    (cross (congrArg Prod.snd e.symm) (Or.inl (congrArg Prod.fst e.symm))).not_ge r
  have v : (Torus.step (base y) (j y),i y) ≠ key x := fun e =>
    (cross (congrArg Prod.snd e.symm) (Or.inr (congrArg Prod.fst e.symm))).not_ge r
  have p : key y ≠ key x := fun e =>
    (parallel a (congrArg Prod.snd e.symm) (Or.inr (congrArg Prod.fst e.symm))).elim
      n.symm (fun d => d.not_ge r)
  have q : (base y,j y) ≠ key x := fun e =>
    (parallel a (congrArg Prod.snd e.symm) (Or.inl (congrArg Prod.fst e.symm))).elim
      n.symm (fun d => d.not_ge r)
  rw [express,express,hit_off u,hit_off v,hit_off p,hit_off q]

lemma order (a : Wide M) (k : Weight f) :
    Order (value f (M := M)) key priority (∫ z, f z ∂haar) where
  measurable := value_meas k
  range _ _ := k.range _
  leave _ _ n r z U := value_leave a f n r z U
  average x U := by
    have p : (base x,i x) ≠ key x := fun e => distinct x (congrArg Prod.snd e)
    have q : (Torus.step (base x) (j x),i x) ≠ key x :=
      fun e => distinct x (congrArg Prod.snd e)
    have u : (base x,j x) ≠ key x := by
      intro e
      have d : base x = start x := congrArg Prod.fst e
      exact step_ne a (base x) (i x) ((step x).trans d.symm)
    simp_rw [express,hit_self,hit_off p,hit_off q,hit_off u]
    simpa only [mul_assoc] using
      shift f k.measurable (U (base x,i x))
        (U (key x) * (U (Torus.step (base x) (j x),i x))⁻¹ * (U (base x,j x))⁻¹)

theorem integral (a : Wide M) (k : Weight f) :
    (∫ U : Field M, ∏ x : Tile M, value f x U ∂prior M) =
      (∫ z, f z ∂haar)^(2*Fintype.card (Node M)) := by
  rw [← count,← card_univ]
  exact product (order a k) univ

end Tile

end
end YMCS.Torus.Vacuum.Forest
