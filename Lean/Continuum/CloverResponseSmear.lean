import CloverResponseParts
import CloverResponseWeak
/-! Weak continuum response of the signed energy and its connected two-mark row, including the contact terms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

variable {P : Period → ℝ} {w w' w'' : ℝ → ℝ}

theorem weak_drive (c : Profile k P) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u)
    (q : TestOn t u w w') :
    Tendsto (fun r => ∫ x in t..u, drive r k x*w x) (approach thermalNode L)
      (𝓝 (-(∫ x in t..u, pressure P L x*w' x))) :=
  (test_pressure c h a b q.cont).neg.congr fun r => (smear_drive r k a b q).symm

theorem weak_bend (c : Profile k P) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u)
    (q : TestOn t u w w') (d : TestOn t u w' w'') :
    Tendsto (fun r => ∫ x in t..u, bend r k x*w x) (approach thermalNode L)
      (𝓝 (∫ x in t..u, pressure P L x*w'' x)) :=
  (test_pressure c h a b d.cont).congr fun r => (smear_bend r k a b q d).symm

lemma smear_row (r : Mesh 1) (k : ℤ) (w : ℝ → ℝ) (t u : ℝ) :
    (∫ x in t..u, rowDifference r k x / r.a^5 * w x) =
      (∫ x in t..u, bend r k x * w x) / (16 * ∏ i, lengths r i) := by
  have g : 0 < 16 * ∏ i, lengths r i :=
    mul_pos (by norm_num) (prod_pos fun i _ =>
      mul_pos r.pos (by exact_mod_cast (r.sides i).property))
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [bend_row,mul_div_assoc (16*_),mul_assoc,mul_div_cancel_left₀ _ g.ne']

theorem weak_row (c : Profile k P) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u)
    (q : TestOn t u w w') (d : TestOn t u w' w'') :
    Tendsto (fun r => ∫ x in t..u, rowDifference r k x / r.a^5 * w x) (approach thermalNode L)
      (𝓝 ((∫ x in t..u, pressure P L x*w'' x) / (16 * ∏ i, L i))) := by
  have g : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have y : Tendsto lengths (approach (thermalNode (R:=1)) L) (𝓝 L) := g.snd_nhds
  have e := tendsto_finsetProd (f:=fun i r => lengths r i) univ
    (fun i _ => (tendsto_pi_nhds.mp y) i)
  have z : 0 < 16 * ∏ i, L i := mul_pos (by norm_num) (prod_pos fun i _ => h i)
  exact ((weak_bend c h a b q d).div (e.const_mul 16) z.ne').congr
    fun r => (smear_row r k w t u).symm

end YMCS.Marked.Replicas
end
