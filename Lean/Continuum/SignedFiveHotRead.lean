import SignedFiveHotScale
import SignedFiveHotCenter
/-! Sharp growth powers from signed concentration, uniformly for all derivatives of fixed order. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {A Z₀ : ℝ} {X : Samples n}

theorem diag_hot (k : ℤ) (l : L ∈ sizes) (h : ℕ) :
    SurfaceBound (approach thermalNode L) id 3 h (diagCurve k) := by
  let d := h+1
  obtain ⟨V,u,r₀⟩ := pays_both L
  obtain ⟨B,p₀,g₀⟩ := hot_census k l (Nat.succ_pos h)
  obtain ⟨C,v,e⟩ := hot_census k (L:=fun _ => 1) (fun _ => zero_lt_one) (Nat.succ_pos h)
  have z₀ := zero_le_one.trans (heat_ge d)
  refine ⟨V*heatFee d,scaleFee h 1 (derivBill B h + derivBill C h) * heatFee d ^ 1,
    mul_nonneg (zero_le_one.trans u) z₀,?_⟩
  filter_upwards [r₀,wide_eventually l,ref_wide L,g₀,(ref_grid_limit L).eventually e]
    with q y a z m₀ n₀
  have g₁ := div_nonneg z₀ (count_positive q).le
  have t₁ := hot_mean (fun _ => cell_pos) g₁ p₀ a (heat_count q y.1 d) m₀
    (h:=h) (by omega) 0 (diag 0)
  have t₂ := hot_mean (fun _ => cell_pos) g₁ v z (heat_count q y.2 d) n₀
    (h:=h) (by omega) 0 (diag 0)
  have c₁ := t₁.sub t₂
  rw [← mul_add,← pow_one (heatFee d / scaleCount q)] at c₁
  have c₂ := c₁.rescale (heat_scale_ge q u d) (add_nonneg (deriv_pos p₀ _) (deriv_pos v _)) z₀
  simp only [pow_one] at c₂ ⊢
  exact c₂

theorem word_hot (k : ℤ) (p : Fin n → Label) (l : X.1 ∈ sizes) (h : ℕ) :
    SurfaceBound (approach fieldNode X) Observation.grid (3*n) h (wordCurve k p) := by
  let d := n+h+1
  obtain ⟨V,u,r₀⟩ := pays_eventually X.1
  obtain ⟨B,v,e⟩ := hot_census k l (Nat.succ_pos (n+h))
  have z₀ := zero_le_one.trans (heat_ge d)
  refine ⟨V*heatFee d,scaleFee h n (wordFee (derivBill B h) h n) * heatFee d ^ n,
    mul_nonneg (zero_le_one.trans u) z₀,?_⟩
  have t₁ := grid_tends X
  filter_upwards [t₁.eventually r₀,t₁.eventually (wide_eventually l),t₁.eventually e]
    with o y a g₁
  have j₀ := hot_center (x:=o.node) (p:=p) (S:=univ) (h:=h) (fun _ => cell_pos)
    (div_nonneg z₀ (count_positive o.grid).le) v a (heat_count o.grid y d) g₁
    continuous_const Heated.empty (by simp)
  rw [card_univ,Fintype.card_fin,zero_add] at j₀
  exact j₀.rescale (heat_scale_ge o.grid u d) (word_fee_pos (deriv_pos v h) _ _) z₀

end YMCS.Marked.Shell.LocalPhase
end
