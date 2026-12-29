import WilsonProfileLimit
/-!
# Interior positivity, symmetry and power majorization survive on the open circle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

variable {G : ℝ → ℝ} (p : Ready θ S v f) (k₀ : Represents S v f G)


lemma Ready.allowed (u : Ready θ S v f) (a : Near S f x t) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in f, 0 < x i ∧ x i < S i := by
  obtain ⟨d,l,r⟩ := padding h
  filter_upwards [u.cool,a.band (δ:=pad t) (by linarith) (by linarith)] with i c y
  exact y.bounds c.period d

lemma Near.turn (a : Near S f x t) (g : Tendsto S f atTop) :
    Near S f (fun i => S i - x i) (1-t) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (show Tendsto _ f _ from a)
  refine h.congr' ?_
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with i q
  rw [Int.cast_sub,Int.cast_natCast,sub_div,div_self (by positivity : (S i:ℝ) ≠ 0)]

variable [NeBot f]
include p k₀ in
theorem Represents.turn (h : t ∈ Set.Ioo (0:ℝ) 1) : G (1-t) = G t := by
  have a := p.samples t
  have s := a.turn p.grows
  have h' : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  refine tendsto_nhds_unique ((k₀ _ h' _ s).congr' ?_) (k₀ _ h _ a)
  filter_upwards [p.cool] with i c
  exact c.turn _

include p k₀ in
theorem Represents.bounds (h : t ∈ Set.Ioo (0:ℝ) 1) :
    1 ≤ G t ∧ G t ≤ modulus θ (pad t) := by
  obtain ⟨d,l,r⟩ := padding h
  have a := p.samples t
  have u := k₀ _ h _ a
  refine ⟨ge_of_tendsto u ?_,le_of_tendsto u ?_⟩
  · filter_upwards [p.cool,p.allowed a h] with i b c
    exact b.floor _ c.1.le c.2
  filter_upwards [p.cool,a.band (δ:=pad t) (by linarith) (by linarith)] with i b c
  exact b.bounded d c

#print axioms Ready.allowed
#print axioms Near.turn
#print axioms Represents.turn
#print axioms Represents.bounds
end YMCS.Torus.WilsonLoop.Profile
