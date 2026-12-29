import CloverShellLayoutPeak
/-! A transfer estimate for a grid with an arbitrary multiplicity of marks in each occupied cell. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
def GroupRate (β : ℝ) (k : ℤ) (n i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (f : Probe) (t : ℝ), 0 < n → laid (radius n) i N (manyLit β n i) f n t →
    readout β k N f ≤ Real.exp (n*B - t/32)

lemma group_leaf (p : 0 < β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β)) (w : Real.log β ≤ (i:ℝ)^3)
    (l : 0 < m) (v : manyLit β n i f m t) (a : 0 ≤ C) :
    readout β k (board (radius n) i) (fill (radius n) i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * ((-1/32)*t + m*overhead k n C)) := by
  refine (spread_leaf p k h q w v).trans (Real.exp_le_exp.mpr ?_)
  have z : 0 < overhead k n C := overhead_pos k n a
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l) z.le)) (by positivity)

theorem group_hot (k : ℤ) (h : L ∈ sizes) (a : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      GroupRate (beta 1 o.a) k n (blocks δ o) o.sides B := by
  obtain ⟨C,D,E,c,d,e,v⟩ := costs_finite k (radius n) a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := overhead_pos k n l
  refine ⟨overhead k n H+E+D+C,by positivity,?_⟩
  filter_upwards [v,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q j w f t u z
  have g := blocks_pos δ o
  refine (on_grid (B:=-1/32) (H:=overhead k n H) q c d e u z
    (fun _ _ _ b x => group_leaf (beta_pos o) k g (w _ (by positivity)).1 j b x l)).trans_eq ?_
  congr 1
  ring
end Unpaired

end YMCS.Marked.Shell
end
