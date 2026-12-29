import CloverShellSmoothSigned
/-! Use the full clover operator estimate to control all longitudinal differences of its signed bands. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}

lemma variation_sub (d h s : ℕ) (f g : ℕ → ℂ) :
    variation d (fun s => f s-g s) h s = variation d f h s - variation d g h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [variation,ih]; ring

def pay (β : ℝ) (k : ℤ) (a b w s : ℕ) : ℂ := Real.exp (penalty β k w s a b)

lemma high_band (g : 0 ≤ β) (t : 0 < i) (q : stripCap β l i m b B)
    (e : 8+(2*i+2*i*h) ≤ s) (p : Label) (j d : ℕ) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (fun s =>
      bandMean β l (dim s m b) p j * pay β l m b (2*i) s) h s‖ ≤
      2*Real.exp (B-j/32)*(d:ℝ)^h := by
  have a := signed_high g l m b d t (band_block β p 1 j 2) e (Real.exp_pos _).le
    (q p 1 (by norm_num) j)
  have c := signed_high g l m b d t (band_block β p (-1) j 2) e (Real.exp_pos _).le
    (q p (-1) (by norm_num) j)
  have z (s : ℕ) : bandMean β l (dim s m b) p j * pay β l m b (2*i) s =
      weightedRead β l m b (2*i) (band β p 1 j) s -
        weightedRead β l m b (2*i) (band β p (-1) j) s := by
    unfold bandMean gapBand
    rw [avg_sub (sample_cont _ _ _ _ _) (sample_cont _ _ _ _ _),sub_mul]
    rfl
  simp only [z,variation_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ ((2*i:ℕ):ℝ)^h)).trans ?_
  rw [mul_add,two_mul (Real.exp _),add_mul]
  exact add_le_add a c

end Unpaired

end YMCS.Marked.Shell
end
