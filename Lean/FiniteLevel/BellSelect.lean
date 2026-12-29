import BellFloor
/-!
# Universal nondegenerate calibration at every integer level
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

lemma find_summit (p : Prices 1 D) (k : ℤ) :
    ∀ᶠ β in atTop, ∃ r ∈ Set.Icc (1/2) (spanFactor k D+1),
      Summit (alternative β unitShape) k β D (β*r) := by
  have q := provide (tendsto_id (x:=atTop)) unit_live
  have r := family_resize q (tendsto_const_nhds (x:=spanFactor k D))
    (zero_lt_one.trans (span_large p k))
  filter_upwards [q.prepaid,q.large.eventually (eventually_ge_atTop 2),r.prepaid] with β a l m
  obtain ⟨x,t⟩ := summit a p k l m
  dsimp only [id_eq] at t
  exact ⟨_,peak_ratio t,by rw [mul_div_cancel₀ _ t.base.ne'];exact t⟩

theorem choose_scale (k : ℤ) :
    ∃ (C c : ℝ) (r : ℝ → ℝ), 0 < c ∧ (∀ β, r β ∈ Set.Icc (1/2) C) ∧
      ∀ {J : Type} {f : Filter J} {b : J → ℝ} {U : J → Shape} {H : Period},
        Tendsto b f atTop → Family f U (fun i => b i * r (b i)) H →
          Standard f U k (fun i => b i * r (b i)) ∧
          ∀ᶠ i in f, c ≤ heat (U i) k (b i * r (b i)) := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  let C := spanFactor k D+1
  let J := fun β x => Summit (alternative β unitShape) k β D (β*x)
  have t (β : ℝ) : ∃ x ∈ Set.Icc (1/2) C, (∃ y ∈ Set.Icc (1/2) C, J β y) → J β x := by
    by_cases h : ∃ y ∈ Set.Icc (1/2) C, J β y
    · obtain ⟨y,j,u⟩ := h
      exact ⟨y,j,fun _ => u⟩
    exact ⟨1,⟨by norm_num,by unfold C;linarith [span_large p k]⟩,fun e => False.elim (h e)⟩
  choose r m s using t
  have d := spend_pos p k
  refine ⟨C,1/(2*spend k D),r,by positivity,m,?_⟩
  intro I f b U H a l
  have g : ∀ᶠ i in f, J (b i) (r (b i)) := (a.eventually (find_summit p k)).mono fun i u => s _ u
  have q := provide a unit_live
  exact ⟨reach (r:=fun i => r (b i)) q g l,reach_floor (r:=fun i => r (b i)) q g l⟩

lemma top_scale {r : ℝ → ℝ} (a : ∀ β, r β ∈ Set.Icc (1/2) C) (q : Tendsto b lmt atTop) :
    Tendsto (fun i => b i*r (b i)) lmt atTop := by
  refine tendsto_atTop_mono' _ ?_ (q.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [q.eventually (eventually_ge_atTop 0)] with i v
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (a _).1 v

#print axioms find_summit
#print axioms choose_scale
#print axioms top_scale
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
