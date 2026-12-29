import LoopTimeBranch
/-!
# Replacing exact curvature by certified enclosures with fixed-separation accuracy
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

abbrev Reading := TestWord → ℕ → ℕ → ℝ

structure Bounds (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) where
  lower : Reading
  upper : Reading
  safe : ∀ v, ∀ᶠ j in atTop, ∀ n,
    lower v n j ≤ G.bent l z v n j ∧ G.bent l z v n j ≤ upper v n j
  precise : ∀ v n, Tendsto (fun j => upper v n j - lower v n j) atTop (𝓝 0)

namespace Bounds
variable (B : G.Bounds l z)

def Pass (μ : ℝ) : Prop :=
  ∃ (v : TestWord) (c : ℝ), 0 < c ∧ ∀ (F : Finset TestWord) (m : ℕ),
    ∃ᶠ j in atTop, c ≤ B.lower v 2 j ∧ ∃ n : ℕ, m ≤ n ∧
      ∀ w ∈ F, G.OpenAt z w n j ∧ B.upper w n j ≤ 2 * Real.exp (-μ)^n

theorem sound (p : B.Pass μ) : G.Joint l z μ := by
  obtain ⟨v,c,h,w⟩ := p
  refine ⟨v,c,h,fun F m => ?_⟩
  have e := (eventually_all_finset F).mpr (fun i _ => B.safe i)
  refine ((w F m).and_eventually ((B.safe v).and e)).mono ?_
  rintro j ⟨⟨a,n,k,d⟩,b,z⟩
  refine ⟨a.trans (b 2).1,n,k,fun i q => ?_⟩
  exact ⟨(d i q).1,(z i q n).2.trans (d i q).2⟩

lemma agree {φ : ℕ → ℕ} (a : StrictMono φ) (g : (G.along φ).HasLimit atTop l S)
    (h : G.At atTop z 1) (v : TestWord) (n : ℕ) :
    Tendsto (B.lower v n ∘ φ) atTop (𝓝 (bendAt S v n)) ∧
    Tendsto (B.upper v n ∘ φ) atTop (𝓝 (bendAt S v n)) := by
  have e := (B.precise v n).comp a.tendsto_atTop
  have k := g.bent (h.along a.tendsto_atTop) v n
  have t := k.sub e
  have u := k.add e
  rw [sub_zero] at t
  rw [add_zero] at u
  have w := a.tendsto_atTop.eventually (B.safe v)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t k ?_ (w.mono fun j p => (p n).1)
    filter_upwards [w] with j p
    exact sub_le_iff_le_add.mpr (by
      simp only [Function.comp_apply,add_sub_cancel]
      exact (p n).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' k u (w.mono fun j p => (p n).2) ?_
  filter_upwards [w] with j p
  change B.upper v n (φ j) ≤ G.bent l z v n (φ j) + (B.upper v n (φ j) - B.lower v n (φ j))
  linarith only [(p n).1]

theorem complete (h : G.At atTop z 1) (p : 0 < μ) (b : G.GappedLimit l μ) :
    B.Pass μ := by
  obtain ⟨φ,_,S,H,i,j,f,A,k,g,x,y⟩ := b
  obtain ⟨v,a⟩ := A.signal_iff.mp x
  obtain ⟨c,u,b⟩ := exists_between a
  have t := h.along k.1.tendsto_atTop
  refine ⟨v,c,u,fun F m => k.1.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
  have e (w : TestWord) := A.sharp_bend p y w m
  have q (w : TestWord) := (B.agree k.1 g h w m).2.eventually_lt_const ((e w).trans_lt
    (show Real.exp (-μ)^m < 2 * Real.exp (-μ)^m by
      linarith only [pow_pos (Real.exp_pos (-μ)) m]))
  have r : ∀ᶠ n in atTop, ∀ w ∈ F, G.OpenAt z w m (φ n) ∧
      B.upper w m (φ n) ≤ 2 * Real.exp (-μ)^m := by
    refine (eventually_all_finset F).mpr fun w _ => ?_
    filter_upwards [q w,g.grows.openAt t w m] with n u₁ u₂
    exact ⟨u₂,u₁.le⟩
  filter_upwards [r,(B.agree k.1 g h v 2).1.eventually_const_lt b] with n h₁ h₂
  exact ⟨h₂.le,m,le_rfl,h₁⟩

theorem exact_test (d : G.Grows atTop) (h : G.At atTop z 1) (p : 0 < μ) :
    B.Pass μ ↔ G.GappedLimit l μ :=
  ⟨fun k => (B.sound k).reconstruct d h p,B.complete h p⟩

end Bounds

end Grid

#print axioms Grid.Bounds.sound
#print axioms Grid.Bounds.agree
#print axioms Grid.Bounds.complete
#print axioms Grid.Bounds.exact_test

end YMCS.Torus.WilsonLoop.Time
