import ArcSlope
/-!
# Propagation from a finite row of equally spaced samples
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

variable {f : ℂ → ℂ}

structure Grid (f : ℂ → ℂ) (K : ℕ) (d ε t B : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall 0 1)
  cap : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ 1
  small : ∀ i < K, ‖f ((i:ℝ)*d:ℝ)‖ ≤ B
  space : 0 < d
  span : (K:ℝ)*d ≤ ε
  short : ε ≤ 1/2
  range : ε ≤ t
  top : t ≤ 1
  budget : 0 ≤ B
  fit : B*(2/d)^K ≤ ε

lemma Grid.iterate (g : Grid f K d ε t B) (u : 0 ≤ x) (v : x ≤ t) (l : n ≤ K) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖h z‖ ≤ (1+4*ε)^n) ∧
      (∀ i, n ≤ i → i < K → ‖h ((i:ℝ)*d:ℝ)‖ ≤ B*(2/d)^n) ∧
      ‖f x‖ ≤ (n:ℝ)*(B*(2/d)^K)+t^n*‖h x‖ := by
  have pd := g.space
  have pe : 0 ≤ ε := (by positivity : (0:ℝ) ≤ K*d).trans g.span
  have pt := u.trans v
  induction n with
  | zero => exact ⟨f,g.diff,by simpa using g.cap,fun i _ j => by simpa using g.small i j,by simp⟩
  | succ n ih =>
    have k := Nat.lt_of_succ_le l
    obtain ⟨h,dh,mh,sh,rh⟩ := ih k.le
    let y := (n:ℝ)*d
    have ha : 0 ≤ y := by unfold y; positivity
    have he : y ≤ ε := (mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ K by exact_mod_cast k.le) pd.le).trans g.span
    have w : 1 ≤ 2/d := (le_div_iff₀ pd).mpr (by
      have a : (1:ℝ) ≤ K := by exact_mod_cast Nat.zero_lt_of_lt k
      have b := le_mul_of_one_le_left pd.le a
      linarith [g.span,g.short])
    have sw : ‖h y‖ ≤ B*(2/d)^K :=
      (sh n le_rfl k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w k.le) g.budget)
    obtain ⟨p,q⟩ := next dh mh (one_le_pow₀ (by linarith)) ha he g.short (sw.trans g.fit)
    refine ⟨dslope h y,p,fun z j => by rw [pow_succ]; exact q z j,?_,?_⟩
    · intro i a b
      have j : (n:ℝ)+1 ≤ i := by exact_mod_cast a
      have e : d ≤ ‖((i:ℝ)*d:ℝ)-(y:ℂ)‖ := by
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        apply le_trans _ (le_abs_self _)
        unfold y
        nlinarith
      refine (step (sh i (by omega) b) (sh n le_rfl k) pd e).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
    · have recov := recover (f:=h) u v ha (he.trans g.range)
      have hit : t^n * ‖h y‖ ≤ B*(2/d)^K :=
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ pt g.top)).trans sw
      calc
        _ ≤ (n:ℝ)*(B*(2/d)^K)+t^n*‖h x‖ := rh
        _ ≤ (n:ℝ)*(B*(2/d)^K)+t^n*(‖h y‖+t*‖dslope h y x‖) := by gcongr
        _ ≤ _ := by rw [Nat.cast_succ,pow_succ]; linarith

theorem Grid.bound (g : Grid f K d ε t B) (u : 0 ≤ x) (v : x ≤ t) :
    ‖f x‖ ≤ (K:ℝ)*(B*(2/d)^K)+(t*(1+4*ε))^K := by
  obtain ⟨h,_,m,_,w⟩ := g.iterate u v le_rfl
  have k := m x (by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg u]
                    exact v.trans g.top)
  rw [mul_pow]
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (pow_nonneg (u.trans v) _)))

#print axioms Grid.iterate
#print axioms Grid.bound
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
