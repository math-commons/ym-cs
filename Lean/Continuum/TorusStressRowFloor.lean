import TorusStressSign
/-! Convert a one-sided order-five row estimate to a lower bound on the signed curvature. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}

def FloorAt (k : ℤ) (L : Period) (a : ℝ) : Prop :=
  ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ᶠ q in approach (thermalNode (R:=1)) L,
    ∀ s ∈ Set.Ioo (1-d) (1+d), -K*q.a^5 ≤ a*rowDifference q k s

lemma vol_limit (L : Period) :
    Tendsto (fun q : Mesh 1 => ∏ i, lengths q i) (approach thermalNode L) (𝓝 (∏ i, L i)) :=
  tendsto_finsetProd (f:=fun i r => lengths r i) univ
    (fun i _ => (tendsto_pi_nhds.mp (mesh_axes L).2) i)

lemma vol_pos (q : Mesh 1) : 0 < ∏ i, lengths q i :=
  prod_pos fun i _ => mul_pos q.pos (by exact_mod_cast (q.sides i).property)

lemma FloorAt.lower (w : FloorAt k L a) (e : L ∈ sizes) :
    Lower (approach thermalNode L) (weight a (fun q => bend q k)) := by
  obtain ⟨d,K,h,n,c⟩ := w
  have j : 0 < ∏ i, L i := prod_pos fun i _ => e i
  refine ⟨d,16*((∏ i, L i)+1)*K,h,by positivity,?_⟩
  filter_upwards [c,(vol_limit L).eventually (gt_mem_nhds (lt_add_one _))] with q b m s u
  have v := vol_pos q
  have g := pow_pos q.pos 5
  have i := mul_le_mul_of_nonneg_left (b s u)
    (show 0 ≤ 16*(∏ i, lengths q i) by positivity)
  have r := mul_le_mul_of_nonneg_right m.le (mul_nonneg n g.le)
  rw [weight,bend_row,← mul_div_assoc,le_div_iff₀ g]
  linear_combination i + 16*r

end YMCS.Marked.Stress
end
