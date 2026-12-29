import SignedFiveCloverCost
import SignedFiveHeatPrice
/-! Uniform raw clover products, including all coincident lattice points. -/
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

lemma Heated.clover (a : Heated m F) (w : Wide N) (x : Site N) (p : Label) :
    Heated (m+1) (fun U => baseY x p U * F U) := by
  have l (U : Field N) : palm N 1 p (slide (x-pivot N) U) = baseY x p U := by
    simpa only [basis,fieldAt,baseY,Complex.ofReal_one,div_one] using
      at_mark (fun _ : Fin 1 => x) 1 (fun _ => p) 0 U
  have g := a.insert x (clover_factor w p)
  simp_rw [l] at g
  exact g

lemma heated_clovers (w : Wide N) (x : Fin n → Site N) (p : Fin n → Label)
    (S : Finset (Fin n)) : Heated S.card (fun U => ∏ i ∈ S, baseY (x i) (p i) U) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Heated.empty (N:=N))
  | @insert i S e ih =>
    simp only [prod_insert e,card_insert_of_notMem e]
    exact ih.clover w _ _

theorem raw_clover_bound (w : Wide N) (p₀ : Products β k N d B) (a : 0 < β)
    (h₀ : 0 < d) (y : n ≤ d) (x : Fin n → Site N) (p : Fin n → Label) :
    ‖Torus.expectation β k (fun U => ∏ i, Y β U (x i) (p i))‖ ≤
      heatFee d ^ n * baseBound d B := by
  have e := heated_clovers w x p univ
  rw [card_univ,Fintype.card_fin] at e
  simp only [beta_Y,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [expect_factor,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le]
  refine (mul_le_mul_of_nonneg_left (e.bound p₀ a h₀ y) (pow_nonneg a.le _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ a.ne']

theorem raw_clover_uniform (k : ℤ) (l : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (x : Fin n → Site q.sides) (p : Fin n → Label),
      ‖Torus.expectation (beta 1 q.a) k (fun U => ∏ i, Y (beta 1 q.a) U (x i) (p i))‖ ≤ C := by
  obtain ⟨B,_,h₀⟩ := all_products k l (Nat.succ_pos n)
  refine ⟨heatFee (n+1) ^ n * baseBound (n+1) B,?_⟩
  filter_upwards [h₀,wide_eventually l] with q e w
  exact raw_clover_bound w e (cell_pos (cell_in q)) (Nat.succ_pos _) (Nat.le_succ _)

end YMCS.Marked.Shell.LocalPhase
end
