import WOffsetRoom
/-! Pass a quantitative strip bound through the spatial test limit at two distinct physical points. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t r₀ c : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)} {R : ℕ → ℤ}
variable (D : Setting M b₀ k X Y θ α γ) {P : StripFrame}
    (pos : 0 < c)
    (room : ∀ᶠ i in atTop, c*span M i ≤ (R i:ℝ) ∧ TimeRoom (M i) (R i) (u i) ∧
      StripFrame.Room P (M i) (X i) (Y i) (R i) (d i))
    (l : Near (span M) atTop d s) (m : Near (span M) atTop f r₀) (h : Near (span M) atTop u t)

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ}
   (F : Response M b₀ k L p q α γ C)

include F in
lemma Response.raw_limit {τ : Date} {z : Area} (a : Near (span M) atTop u τ.val)
    (s : Separated α γ z) (e : Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z)) :
    Tendsto (fun i => ratio M b₀ k (fun i => L i p) (fun i => L i q) u i (v i))
      atTop (𝓝 (C (τ,z)+1)) := by
  have y := F.sharp τ u a z s v (fun _ => 0) (by simpa only [sub_zero] using e)
  simpa only [ratio,StripFrame.read,plate,displacement,sub_zero,sub_add_cancel] using y.add_const (1:ℂ)

include D pos room l m in
lemma Setting.segment (e : |r₀-s| < c) (v : ∀ i, Plane.Base (M i)) {A B : ℂ}
    (a : Tendsto (fun i => ratio M b₀ k X Y u i (P.offset (v i) (d i))) atTop (𝓝 (A+1)))
    (b : Tendsto (fun i => ratio M b₀ k X Y u i (P.offset (v i) (f i))) atTop (𝓝 (B+1))) :
    ‖B-A‖ ≤ holderCost θ c * (|r₀-s|/c) ^ exponent θ := by
  obtain ⟨i,y⟩ := D.A.prices.cool.exists
  have g := y.power
  have r : 0 ≤ exponent θ := by unfold exponent;positivity
  have w := ((travel_limit l m c).rpow_const (p:=exponent θ) (.inr r)).const_mul
    (holderCost θ c)
  have t := le_of_tendsto_of_tendsto (b.sub a).norm w (D.space_price pos room l m e v)
  rwa [add_sub_add_right_eq_sub] at t

#print axioms Response.raw_limit
#print axioms Setting.segment

end YMCS.Torus.WilsonLoop.Time.Separation
