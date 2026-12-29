import PrincipalDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

def posK (x : Datum) (z : ℂ) (i : Axis) := u (x.v z i) ^ x.n.val - 1
def negK (x : Datum) (z : ℂ) (i : Axis) := u (-x.v z i) ^ x.n.val - 1

lemma tile_eq (i : Axis) (z : ℂ) :
    x.tile z i * x.ratio z i = x.posK z i * x.negK z i := by
  have a (p : ℂ) : u p ^ x.n.val - 1 =
      x.n.val * digit x.n.val p * (u p - 1) := by
    rw [digit,mul_div_cancel₀ _ (show (x.n.val:ℂ) ≠ 0 by exact_mod_cast x.n.pos.ne'),geom_sum_mul]
  rw [tile,ratio,posK,negK,flip,a,a]
  ring

lemma pow_cost (n : ℕ) (p : ℂ) (h : n*|p.im| ≤ 1) :
    ‖u p ^ n - 1‖ ≤ 4 := by
  have t : ‖u p.re ^ n‖ = 1 := by simp [norm_pow,u,Complex.norm_exp_I_mul_ofReal]
  have a := (norm_le_norm_sub_add (u p ^ n) (u p.re ^ n)).trans
    (add_le_add_left (powers n h) _)
  linarith [norm_sub_le (u p ^ n) 1,norm_one (α := ℂ)]

lemma imag_cost (i : Axis) (hz : ‖z‖ ≤ 1/16) : x.n.val * |(x.v z i).im| ≤ (1:ℝ) := by
  have a := (Complex.abs_im_le_norm (eps x.dir i z)).trans ((eps_le _ _ _).trans hz)
  rw [v,← Nat.abs_cast (R := ℝ) x.n.val,← abs_mul,line_im]
  linarith

theorem pos_uniform (i : Axis) : Uniform (fun x : Datum => fun z => x.posK z i) := by
  refine ⟨1/16,4,by norm_num,by norm_num,?_⟩
  intro b z h
  refine ⟨?_,pow_cost _ _ (imag_cost b i h)⟩
  have d : DifferentiableAt ℂ (fun a => b.v a i) z := diff_line _ _ _ _ _ _
  unfold posK u
  fun_prop

theorem neg_uniform (i : Axis) : Uniform (fun x : Datum => fun z => x.negK z i) := by
  refine ⟨1/16,4,by norm_num,by norm_num,?_⟩
  intro b z h
  refine ⟨?_,pow_cost _ (-b.v z i) (by simpa using imag_cost b i h)⟩
  have d : DifferentiableAt ℂ (fun a => b.v a i) z := diff_line _ _ _ _ _ _
  unfold negK u
  fun_prop

theorem tile_uniform (i : Axis) : Uniform (fun x : Datum => fun z => x.tile z i) := by
  obtain ⟨r,h,b⟩ := (ratio_uniform i).lower (a := 1/4) (by norm_num) (fun y => ratio_lower y i)
  refine ⟨min r (1/16),128,by positivity,by norm_num,?_⟩
  intro y z hz
  constructor
  · have d : DifferentiableAt ℂ (fun a => y.v a i) z := diff_line _ _ _ _ _ _
    unfold tile t
    fun_prop
  have h' := imag_cost y i (le_min_iff.mp hz).2
  have c := mul_le_mul (pow_cost _ (y.v z i) h')
    (pow_cost y.n.val (-y.v z i) (by simpa using h')) (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at c
  change ‖y.posK z i * y.negK z i‖ ≤ _ at c
  rw [← tile_eq,norm_mul] at c
  have e : 1/4/2 ≤ ‖y.ratio z i‖ := b y z (le_min_iff.mp hz).1
  change ‖y.tile z i‖ ≤ _
  nlinarith [norm_nonneg (y.tile z i)]

end Datum
end
end YMCS.Torus.Schur.Window
