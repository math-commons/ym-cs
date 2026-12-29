import CloverResponseRamp
import CloverResponseFeedback
/-! A continuum theorem for integrated, reference-subtracted connected pairs, with every contact term retained. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

theorem hat_limit (k : ℤ) (h : L ∈ sizes) (p : 0 < t) (q : t < u) (s : u < v) :
    ∃ z, Tendsto (fun r => hat r k t u v) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨_,b⟩ := balance_limit k h p
  obtain ⟨_,c⟩ := balance_limit k h (p.trans q)
  obtain ⟨_,d⟩ := balance_limit k h ((p.trans q).trans s)
  exact ⟨_,(((d.sub c).div_const (v-u)).sub ((c.sub b).div_const (u-t))).congr
    (fun r => (hat_eq r k p q s).symm)⟩

def rowHat (r : Mesh 1) (k : ℤ) (t u v : ℝ) :=
  (∫ x in t..u, (x-t) * (rowDifference r k x / r.a^5)) / (u-t) -
    (∫ x in u..v, (x-v) * (rowDifference r k x / r.a^5)) / (v-u)

lemma row_hat_eq (r : Mesh 1) (k : ℤ) (t u v : ℝ) :
    rowHat r k t u v = hat r k t u v / (16 * ∏ i, lengths r i) := by
  have g : 0 < 16 * ∏ i, lengths r i :=
    mul_pos (by norm_num) (prod_pos fun i _ =>
      mul_pos r.pos (by exact_mod_cast (r.sides i).property))
  have e (a x : ℝ) :
      (x-a) * (rowDifference r k x / r.a^5) =
        (x-a) * bend r k x / (16 * ∏ i, lengths r i) := by
    rw [bend_row,mul_div_assoc (16*_),mul_div_assoc (x-a) ((16*_)*_),mul_div_cancel_left₀ _ g.ne']
  simp only [rowHat,e,intervalIntegral.integral_div,hat]
  ring

theorem row_hat_limit (k : ℤ) (h : L ∈ sizes) (p : 0 < t) (q : t < u) (s : u < v) :
    ∃ z, Tendsto (fun r => rowHat r k t u v) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨_,d⟩ := hat_limit k h p q s
  have g : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have b : Tendsto lengths (approach (thermalNode (R:=1)) L) (𝓝 L) := g.snd_nhds
  have e := tendsto_finsetProd (f:=fun i r => lengths r i) univ
    (fun i _ => (tendsto_pi_nhds.mp b) i)
  have a : 0 < 16 * ∏ i, L i := mul_pos (by norm_num) (prod_pos fun i _ => h i)
  exact ⟨_,(d.div (e.const_mul 16) a.ne').congr (fun r => (row_hat_eq r k t u v).symm)⟩

end YMCS.Marked.Replicas
end
