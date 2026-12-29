import CloverResponseRow
import CloverResponseWindow
/-! An order-five row comparison controls the derivative at unit coupling, uniformly over moving box shapes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def rowDifference (r : Mesh 1) (k : ℤ) (t : ℝ) :=
  row r.sides k (beta 1 r.a * t) -
    row (cube r.ref) k (beta 1 r.a * t)

lemma bend_row (r : Mesh 1) (k : ℤ) (t : ℝ) :
    bend r k t = 16 * (∏ i, lengths r i) * rowDifference r k t / r.a^5 := by
  have q := r.pos
  rw [bend,excessVar,variance_row,variance_row,← mul_assoc (volumeRatio r),
    cube_vol,← mul_sub,box_vol,rowDifference,beta,mul_one]
  field_simp
  ring

def Integrated (k : ℤ) (L : Period) :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ᶠ r in approach (thermalNode (R:=1)) L,
    ∀ t ∈ Set.Ioo 1 (1+δ), |rowDifference r k t| ≤ K*r.a^5

theorem window_of_rows (l : L ∈ sizes) (h : Integrated k L) : Window k L := by
  obtain ⟨δ,K,p,q,g⟩ := h
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have b : Tendsto lengths (approach (thermalNode (R:=1)) L) (𝓝 L) := v.snd_nhds
  have e := tendsto_finsetProd (f:=fun i r => lengths r i) univ
    (fun i _ => (tendsto_pi_nhds.mp b) i)
  have a : 0 < ∏ i, L i := prod_pos fun i _ => l i
  refine window_of_bound (C:=16*((∏ i, L i)+1)*K) p (by positivity) ?_
  filter_upwards [g,e.eventually (gt_mem_nhds (lt_add_one _))] with r d j t y
  have s : 0 < ∏ i, lengths r i :=
    prod_pos fun i _ => mul_pos r.pos (by exact_mod_cast (r.sides i).property)
  have x := pow_pos r.pos 5
  change (∏ i, lengths r i) < (∏ i, L i)+1 at j
  rw [bend_row,abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) s),abs_of_pos x,
    div_le_iff₀ x,mul_assoc (16*_) K]
  exact mul_le_mul (mul_le_mul_of_nonneg_left j.le (by norm_num)) (d t y)
    (abs_nonneg _) (by positivity)

end YMCS.Marked.Replicas
end
