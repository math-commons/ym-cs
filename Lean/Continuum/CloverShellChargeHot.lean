import CloverShellChargeLarge
/-! Any real test cut down to high local clover energy has a uniform exponentially small signed expectation. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}

theorem terminal_hot (p : 0 ≤ β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*i) (Torus.gauge β)) (t : Real.log β ≤ (i:ℝ)^3) (v : Hot i s f) :
    readout β k (board 7 i) (fill 7 i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * (512*tariff k + 8*C + 1 - β*s/16)) := by
  unfold tiltedCube at q
  rw [← board_eq] at q
  have a := hot_large h (gauge_continuous β) (fun U => (gauge_pos β U).le) p q v
  refine ((terminal_bound p k _ _).trans (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,board_volume 7 h,logRate]
  push_cast
  linarith only [t,show 0 ≤ (i:ℝ)^3 by positivity]

theorem signed_hot (k : ℤ) (h : L ∈ sizes) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (s : ℝ) (f : Probe), (∀ t, block 7 t f) → Hot (blocks δ o) s f →
        readout (beta 1 o.a) k o.sides f ≤ Real.exp (B - beta 1 o.a*s/16) := by
  obtain ⟨δ,p,b⟩ := moving_chess k h 7
  obtain ⟨C,c,v⟩ := cube_tilts 0
  have u := tariff_nn k
  refine ⟨δ,512*tariff k+8*C+2,p,by positivity,?_⟩
  filter_upwards [b 1 zero_lt_one,log_fit (r:=id) (spacing L) p,
    (large_beta (r:=id) (spacing L)).eventually v] with o y t w s f z l
  have g := blocks_pos δ o
  refine (remove_power g (y _ z)
    (terminal_hot (beta_pos o).le k g (w _ (by positivity)).1 t l)).trans_eq ?_
  congr 1
  ring

end Unpaired

end YMCS.Marked.Shell
end
