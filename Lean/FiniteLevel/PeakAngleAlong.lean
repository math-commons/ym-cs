import PeakAngleShift
/-!
# Control along every path in the rooted window
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
def angleCurl (W : Field M) := rawCurl 1 (colors (Vacuum.coord W))

theorem RootChart.along_error (p : RootChart U o r) (a₀ : Cap U r) (hr : 0 < r)
    (sm : r ≤ 1/300) (low : d ≤ 2*r^4) (m : Moved U W d) (i : Axis)
    (q : List (Axis × Bool)) (x : Site M) (ht : dist (locate o) (locate x) + q.length + 1 ≤ t) :
    ‖along (direct U) q (raw U i) x - along (direct (blank M)) q (angleCurl W i) x‖ ≤
      58*(allowance t r)^2 + q.length*(2*allowance t r*r^2) := by
  induction q generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at ht ⊢
    have y : Reached o x t := (le_add_of_nonneg_right zero_le_one).trans ht
    apply link_curl x i (p.edge_test hr sm low m y)
    intro j k
    exact p.edge_test hr sm low m ((show dist _ _ ≤ _ from Reached.up (o:=o) (x:=x) (t:=dist (locate o) (locate x)) le_rfl j).trans ht) k
  | cons f q ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at ht ⊢
    have ht₀ : 0 ≤ t := le_trans (by positivity) ht
    have h₀ : Reached o x (dist (locate o) (locate x)) := le_rfl
    have h₁ : Reached o x t := by unfold Reached; linarith only [ht,Nat.cast_nonneg (α:=ℝ) q.length]
    have use (y : Site M) (e : Reached o y (dist (locate o) (locate x)+1))
        (g : SU) (hg : op.d g 1 ≤ allowance t r) :
        ‖along (direct U) q (raw U i) y - along (direct (blank M)) q (angleCurl W i) y‖ +
          2*op.d g 1*‖along (direct U) q (raw U i) y‖ ≤
          58*(allowance t r)^2 + (q.length+1:ℝ)*(2*allowance t r*r^2) := by
      have aa := le_trans (sq_nonneg r) (allowance_lb ht₀ r)
      have h₂ := ih y (by unfold Reached at e; linarith only [e,ht])
      exact (add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
        (a₀.at_site _ _ _) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    rcases f with ⟨j,f⟩
    cases f
    · change ‖direct U j _ x - direct (blank M) j _ x‖ ≤ _
      rw [direct_at,blank_at]
      exact (move_forward _ _ _).trans (use _ (h₀.up j) _ (p.cost h₁ j))
    change ‖(direct U j).symm _ x - (direct (blank M) j).symm _ x‖ ≤ _
    rw [prior_at,blank_back,slide,← sub_eq_add_neg]
    have b : Reached o (prior x j) t := (show dist _ _ ≤ _ from h₀.down j).trans
      (by linarith only [ht,Nat.cast_nonneg (α:=ℝ) q.length])
    exact (move_back _ _ _).trans (use _ (h₀.down j) _ (p.cost b j))

#print axioms RootChart.along_error

end YMCS.Peak.Lattice
