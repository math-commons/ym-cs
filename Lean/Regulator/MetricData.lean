import LineAnalytic

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

/-- One point of an arbitrary Wilson mesh, with all its noise
suffixes. The separation bound is independent of the finite history. -/
structure Datum where
  grid : Shape
  q : Mode grid
  dir : Axis
  n : ℕ+
  d : ℕ
  a : ℕ → ℕ+
  growth : ∀ j ∈ range d, (2:ℝ)^j ≤ (a j).val

namespace Datum
variable (x : Datum) (τ : ℝ)
def extra (x : Datum) (τ : ℝ) (z : ℂ) (i : Axis) :=
  bareTail x.n x.q x.dir i z +
    (τ:ℂ) * ∑ j ∈ range x.d, drift (x.a j) x.q x.dir i z

def v (x : Datum) (z : ℂ) := line x.n x.q x.dir central z
def ratio (x : Datum) (z : ℂ) (i : Axis) :=
  digit x.n.val (x.v z i) * digit x.n.val (-x.v z i)
def tile (x : Datum) (z : ℂ) (i : Axis) := (x.n.val:ℂ)^2 * t (x.v z i)
def mass (x : Datum) (z : ℂ) := ∑ i, x.tile z i
def lead (x : Datum) (z : ℂ) := (∏ i, x.ratio z i)^4
def num (x : Datum) (τ : ℝ) (z : ℂ) (i : Axis) :=
  x.lead z * x.ratio z i + x.mass z * x.extra τ z i
def den (x : Datum) (τ : ℝ) (z : ℂ) :=
  1 - ∑ i, x.tile z i * x.extra τ z i / x.num τ z i
def metric (x : Datum) (τ : ℝ) (z : ℂ) (i j : Axis) :=
  x.lead z / (x.num τ z i * x.num τ z j * x.den τ z)

lemma mass_eq (x : Datum) (z : ℂ) :
    x.mass z = (x.n.val:ℂ)^2 * IntervalSymbol.omega (x.v z) := by
  rw [mass,IntervalSymbol.omega,mul_sum]
  rfl

lemma extra_diff (hz : ‖z‖ ≤ 1/16) (i : Axis) :
    DifferentiableAt ℂ (fun a => x.extra τ a i) z :=
  (diff_bare _ _ _ _ hz).add ((differentiableAt_const _).mul
    (DifferentiableAt.fun_sum (fun j _ => diff_drift (x.a j) x.q x.dir i z)))

theorem extra_uniform (τ : ℝ) (i : Axis) : Uniform (fun x : Datum => fun z => x.extra τ z i) := by
  refine ⟨1/16,27*(16*A^2)+‖(τ:ℂ)‖*(36*A^2),by norm_num,by unfold A; positivity,?_⟩
  intro b z h
  refine ⟨extra_diff b τ h i,(norm_add_le _ _).trans (add_le_add (other_bound _ _ _ _ h) ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (noises b.d (fun j => (b.a j).val)
    (fun j => moved (b.a j) b.q b.dir z h) b.growth i) (norm_nonneg _)

lemma central_mem (l : ℕ+) (q : Mode M) : central ∈ (actual l q).labels := by
  change central ∈ (fiber l q).image (label l M)
  rw [full_fiber]
  exact mem_product.mpr ⟨zero_slot _ _ _,mem_product.mpr ⟨zero_slot _ _ _,zero_slot _ _ _⟩⟩

lemma v_zero (x : Datum) (i : Axis) :
    x.v 0 i = ((freq x.q i / x.n.val : ℝ) : ℂ) := by
  have t : idx central i = 0 := by fin_cases i <;> rfl
  simp [v,line_zero,actual,lifted,t]

end Datum
end
end YMCS.Torus.Schur.Window
