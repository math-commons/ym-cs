import PlateauCorners
/-!
# A single middle cube provides every lower trace bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}

lemma pair_mid (w : HeatList f X) (p : t ∈ Set.Icc (1:ℝ) 3) :
    2*exp (f 2) ≤ exp (f t) + exp (f (4-t)) := by
  have i := one_pos.trans_le p.1
  have j : 0 < 4-t := by linarith [p.2]
  have a := (heat_convex w).2 (Set.mem_Ioi.mpr i) (Set.mem_Ioi.mpr j)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*t+1/2*(4-t) = 2 by ring] at a
  have c := convexOn_exp.2 (Set.mem_univ (f t)) (Set.mem_univ (f (4-t)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at c
  linarith only [(exp_le_exp.mpr a).trans c]

lemma mirror_range (p : t ∈ Set.Icc (1:ℝ) 3) : 4-t ∈ Set.Icc (1:ℝ) 3 :=
  ⟨by linarith [p.2],by linarith [p.1]⟩

lemma Corners.lower (h : Corners F C) (w : Trace F)
    (i : t ∈ Set.Icc (1:ℝ) 3) (j : x ∈ Set.Icc (1:ℝ) 3) (k : y ∈ Set.Icc (1:ℝ) 3) :
    8*exp (F 2 2 2) - 7*C ≤ exp (F t x y) := by
  have v : (2:ℝ) ∈ Set.Icc (1:ℝ) 3 := by constructor <;> norm_num
  have a := pair_mid (w.lists two_pos two_pos).choose_spec j
  have b := pair_mid (w.lists two_pos (one_pos.trans_le j.1)).choose_spec k
  have c := pair_mid (w.lists (one_pos.trans_le j.1) (one_pos.trans_le k.1)).choose_spec i
  rw [w.turn two_pos two_pos (one_pos.trans_le j.1)] at b
  rw [w.turn two_pos (one_pos.trans_le j.1) (one_pos.trans_le k.1)] at c
  linarith only [a,b,c,h.upper w (mirror_range j) v v,h.upper w (mirror_range k) v j,
    h.upper w (mirror_range i) j k]

theorem Corners.patch (h : Corners F (d+δ/7)) (w : Trace F)
    (c : exp (F 2 2 2) = d) (e : 0 ≤ δ) (j : x ∈ Set.Icc (1:ℝ) 3)
    (k : y ∈ Set.Icc (1:ℝ) 3) : Flat (fun t => F t x y) d 3 δ := by
  intro t i
  rw [abs_le]
  constructor <;> linarith only [e,c,h.upper w i j k,h.lower w i j k]

#print axioms pair_mid
#print axioms Corners.lower
#print axioms Corners.patch
end YMCS.Marked.FiniteLevel.Plateau
