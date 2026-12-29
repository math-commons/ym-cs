import SeriesAction

open Finset
namespace YMCS.AbsoluteComposition
open AbsoluteSeries SpatialCost UniformSpace
open scoped Classical
noncomputable section

variable {X J Z : Type*} (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1)

include h

lemma on_atom (m : X →₀ ℕ) (c : ℂ) :
    action T h (atom m c) = atom 0 c * m.prod (fun a n => T a ^ n) := acts T m c

lemma on_const (c : ℂ) : action T h (atom 0 c) = atom 0 c := by
  rw [on_atom,Finsupp.prod_zero_index,mul_one]

lemma on_pair (m n : X →₀ ℕ) (c d : ℂ) :
    action T h (atom m c * atom n d) = action T h (atom m c) * action T h (atom n d) := by
  rw [atom_mul,on_atom,on_atom,on_atom,Finsupp.prod_add_index'
    (fun _ => pow_zero _) (fun _ => pow_add _),mul_mul_mul_comm (atom 0 c),
    atom_mul,add_zero]

lemma left (m : X →₀ ℕ) (c : ℂ) (F : Series X) :
    action T h (atom m c * F) = action T h (atom m c) * action T h F := by
  have a := ((reconstruct F).mul_left (atom m c)).map (action T h) (continuous_action T h)
  have b := ((reconstruct F).map (action T h) (continuous_action T h)).mul_left
    (action T h (atom m c))
  exact a.unique (b.congr_fun fun i => (on_pair T h m i c _))

theorem times (F G : Series X) :
    action T h (F * G) = action T h F * action T h G := by
  have a := ((reconstruct F).mul_right G).map (action T h) (continuous_action T h)
  have b := ((reconstruct F).map (action T h) (continuous_action T h)).mul_right
    (action T h G)
  exact a.unique (b.congr_fun fun i => (left T h i _ G))

def applyRows (h : ∀ i, ‖T i‖ ≤ 1) : Series X →+* Series J where
  __ := action T h
  map_one' := by
    change action T h (1 : Series X) = 1
    simpa only [atom,← AddMonoidAlgebra.one_def,Completion.coe_one] using on_const T h 1
  map_mul' := times T h

lemma continuous_applyRows : Continuous (applyRows T h) := continuous_action T h

lemma on_block (m : X →₀ ℕ) (c : ℂ) :
    applyRows T h (atom m c) = atom 0 c * ∏ z ∈ slots m, T z.1 := by
  rw [word]; exact on_atom T h _ _

end
end YMCS.AbsoluteComposition
