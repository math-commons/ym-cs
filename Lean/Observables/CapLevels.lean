import CapForward

/-!
# Summable error for replacing each adjacent change by its retained version
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}


lemma window_up (h : F ∈ ObservationWindow a V M) (l : ℕ+) (i : ℕ) :
    F*l.val^i ∈ ObservationWindow a V (meshSteps l i M) := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one,show meshSteps l 0 M = M by
      funext j; apply Subtype.ext; change (M j).val*l.val^0 = (M j).val; simp]
    exact h
  | succ i ih =>
    rw [steps_next,show F*(l.val:ℝ)^(i+1) = l.val*(F*l.val^i) by rw [pow_succ];ring]
    exact ⟨mul_pos (by positivity) ih.1,enlarge_window ih.2 l⟩

def atLevel (S : CapScheme l τ k) (M : Shape) (u : ℝ × ℕ) (j : ℕ)
    (J : Laws (Cells.fine l (meshSteps l j M))) :=
  included S _ (l.val*(u.1*l.val^j)) (u.2-(j+1)) J

def capChange (S : CapScheme l τ k) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (u : ℝ × ℕ) (j : ℕ) (J : Laws (Cells.fine l (meshSteps l j M))) :=
  localCostAt S _ A P (u.1*l.val^j) J

lemma change_formula (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) (p : j < u.2) :
    changeAt l τ k M A P u j =
      forwardWord l τ (meshSteps l j M) A P (u.1*l.val^j)
        (outputLaw l τ k (u.2-(j+1)) (l.val*(u.1*l.val^j)) (Cells.fine l (meshSteps l j M))) := by
  rw [changeAt,stage,stage,rephase,rephase,steps_next,
    show u.1 * (l.val:ℝ)^(j+1) = l.val * (u.1*l.val^j) by rw [pow_succ];ring,
    show u.2-j = u.2-(j+1)+1 by omega]
  rfl

lemma powers_grow (h : 1 < l.val) (j : ℕ) : (j:ℝ) ≤ (l.val:ℝ)^j := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_left h j)

theorem cap_levels (r : ReturnsWords S.setup S.rate S.bound S.saving n V)
    (h : 1 < l.val) (v : 0 < V) (f : 0 < F) (y : ∀ i, periods M F i < min 1 V) :
    ∃ (e : ℕ → ℝ) (j₀ : ℕ), Summable e ∧ ∀ᶠ u in band F, ∀ j : ℕ, j₀ ≤ j → j < u.2 →
      (∃ J, atLevel S M u j J) ∧ ∀ J, atLevel S M u j J →
        (J.inner S.setup.r₀).trace ≠ 0 ∧ ∀ (A : Locations n) (P : Fin n → Label),
        ‖changeAt l τ k M A P u j - capChange S M A P u j J‖ ≤ e j := by
  obtain ⟨a,x,t⟩ := room v f y
  obtain ⟨z,q,g⟩ := cap_forward_all (S:=S) r x
  have l₀ : (1:ℝ) < l.val := by exact_mod_cast h
  have w : Tendsto (fun j : ℕ => F/2*(l.val:ℝ)^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt l₀).const_mul_atTop (by positivity)
  obtain ⟨B,d⟩ := eventually_atTop.mp g
  obtain ⟨j₀,u⟩ := eventually_atTop.mp (w.eventually (eventually_ge_atTop B))
  have i := summable_geometric_of_lt_one (exp_pos (-(z*(F/2)))).le
    (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  refine ⟨fun j => 2*exp (-(z*(F/2)))^j,j₀,i.mul_left _,?_⟩
  have m : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  filter_upwards [m.eventually (lt_mem_nhds (half_lt_self f)),m.eventually t]
    with u' p o j b a'
  have t₀ := (u _ b).trans (mul_le_mul_of_nonneg_right p.le
    (show 0 ≤ (l.val:ℝ)^j by positivity))
  obtain ⟨c,r₀⟩ := d _ t₀ _ (window_up o l j) (u'.2-(j+1))
  refine ⟨c,fun J i₁ => ⟨(r₀ J i₁).1,fun A P => ?_⟩⟩
  rw [change_formula l τ k M A P _ _ a']
  refine ((r₀ J i₁).2 A P).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← exp_nat_mul,exp_le_exp]
  have v₀ := mul_le_mul p.le (powers_grow h j) (Nat.cast_nonneg j) (show 0 ≤ u'.1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left v₀ q.le]

#print axioms window_up
#print axioms change_formula
#print axioms powers_grow
#print axioms cap_levels

end YMCS.Marked.XJ.Match.Compatible
