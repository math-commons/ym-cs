import CloverShellOpGridLimit
/-! Uniform estimate for the genuine signed joint integral of a grid of high-energy tests. The thresholds add at every order. -/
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

def active (β : ℝ) (i : ℕ) (f : Probe) (n : ℕ) (t : ℝ) :=
  n = 1 ∧ Hot i (t/(2*β)) f

def GridRate (β : ℝ) (k : ℤ) (i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (f : Probe) (n : ℕ) (t : ℝ), 0 < n → laid 7 i N (active β i) f n t →
    readout β k N f ≤ Real.exp (n*B - t/32)

lemma leaf_rate (p : 0 < β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*i) (Torus.gauge β)) (w : Real.log β ≤ (i:ℝ)^3)
    (v : active β i f n t) :
    readout β k (board 7 i) (fill 7 i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * ((-1/32)*t + n*(512*tariff k+8*C+1))) := by
  obtain ⟨rfl,g⟩ := v
  refine (terminal_hot p.le k h q w g).trans_eq ?_
  rw [show β*(t/(2*β))/16 = t/32 by field_simp; ring]
  push_cast
  congr 1
  ring

theorem grid_hot (k : ℤ) (h : L ∈ sizes) (a : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      GridRate (beta 1 o.a) k (blocks δ o) o.sides B := by
  obtain ⟨C,D,E,c,d,e,v⟩ := costs_finite k 7 a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := tariff_nn k
  refine ⟨512*tariff k+8*H+1+E+D+C,by positivity,?_⟩
  filter_upwards [v,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q j w f n t u z
  have g := blocks_pos δ o
  refine (on_grid (B:=-1/32) (H:=512*tariff k+8*H+1) q c d e u z
    (fun _ _ _ _ x => leaf_rate (beta_pos o) k g (w _ (by positivity)).1 j x)).trans_eq ?_
  congr 1
  ring

end Unpaired

end YMCS.Marked.Shell
end
