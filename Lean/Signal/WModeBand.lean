import WModeReverse
/-! A date away from contact detects a strict increase above the midpoint in some odd mode. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

lemma center_band (p : EvenBox N) (b : c ≤ 1/2) :
    inter (N 2).val c ((N 2).val/2) := by
  obtain ⟨n,g⟩ := p 2
  unfold endIndex at g
  have w : (0:ℝ) < (N 2).val := by exact_mod_cast (N 2).pos
  have h : 2*(((N 2).val:ℤ)/2:ℤ) = ((N 2).val:ℤ) := by omega
  have z : (((((N 2).val:ℤ)/2:ℤ):ℝ) / (N 2).val) = 1/2 := by
    apply (div_eq_iff w.ne').mpr
    have a : 2*((((N 2).val:ℤ)/2:ℤ):ℝ) = ((N 2).val:ℝ) := by exact_mod_cast h
    linarith only [a]
  unfold inter
  rw [z]
  exact ⟨b,by linarith only [b]⟩

def jump (N : Shape) (β : ℝ) (k a : ℕ) (t : ℤ) (F : C(Area,ℂ)) :=
  (signal N β k a t (contrast F) - signal N β k a ((N 2).val/2) (contrast F)).re

def Detector (F : C(Area,ℂ)) (θ c ε : ℝ) (S : Finset Index) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ m ∈ S, Odd (m 0)) ∧
  ∀ {N : Shape} {β : ℝ} {k a : ℕ} {t : ℤ}, Priced N β k a θ →
    inter (N 2).val c t → ε ≤ jump N β k a t F →
    ∃ m ∈ S, δ < gain N β k a t m

theorem odd_band (F : C(Area,ℂ)) (f : ∀ x, ‖contrast F x‖ ≤ 1) (θ : ℝ) {ε : ℝ}
    (l : 0 < c) (b : c ≤ 1/2) (e : 0 < ε) : ∃ S δ, Detector F θ c ε S δ := by
  have y : 0 < (modulus θ c + 1)+(modulus θ c + 1) := by unfold modulus;positivity
  obtain ⟨S,δ,w,o,a⟩ := finite_list F y e
  refine ⟨S ∪ S.image Neg.neg,δ,w,?_,?_⟩
  · intro m g
    rcases mem_union.mp g with j|j
    · exact o _ j
    obtain ⟨u,i,rfl⟩ := mem_image.mp j
    exact (o _ i).neg
  intro N β k n t p h v
  have u := center_band p.box b
  have x := v.trans (Complex.re_le_norm _)
  rw [diff_contrast] at x
  obtain ⟨m,j,s⟩ := a N (diff N β k n t ((N 2).val/2)) _ (fun x => (norm_sub_le _ _).trans
    (add_le_add (bounded p l h x) (bounded p l u x)))
    (sample_card (N:=N) (f:=fun y => contrast F (chart N y)) (fun _ => f _)) x
  rw [size_gain p l h u] at s
  rcases lt_abs.mp s with g|g
  · exact ⟨m,mem_union_left _ j,g⟩
  have i := h.bounds (N 2).pos l
  exact ⟨-m,mem_union_right _ (mem_image_of_mem Neg.neg j),
    by linarith only [g,gain_opposite p i.1 i.2 m]⟩

#print axioms odd_band

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
