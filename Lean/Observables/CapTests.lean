import CapLevels

/-!
# A sufficient test on analytic restricted histories with one unrestricted output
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


def RetainedControl (S : CapScheme l τ k) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ (e : ℕ → ℝ) (J : ℕ), Summable e ∧ ∀ᶠ u in band F, ∀ j : ℕ, J ≤ j → j < u.2 →
    ∃ I, atLevel S M u j I ∧ ‖capChange S M A P u j I‖ ≤ e j

lemma retained_iff (r : ReturnsWords S.setup S.rate S.bound S.saving n V)
    (h : 1 < l.val) (v : 0 < V) (f : 0 < F) (y : ∀ i, periods M F i < min 1 V) :
    RetainedControl S M A P F ↔ StepControl l τ k M A P F := by
  obtain ⟨e,J,t,z⟩ := cap_levels (S:=S) r h v f y
  constructor
  · rintro ⟨c,K,g,d⟩
    refine ⟨fun i => e i+c i,max J K,t.add g,?_⟩
    filter_upwards [z,d] with u x b j a p
    obtain ⟨I,l,w⟩ := b j ((le_max_right _ _).trans a) p
    have q := (x j ((le_max_left _ _).trans a) p).2 _ l
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (q.2 A P) w)
  rintro ⟨c,K,g,d⟩
  refine ⟨fun i => e i+c i,max J K,t.add g,?_⟩
  filter_upwards [z,d] with u x b j a p
  obtain ⟨⟨I,l⟩,q⟩ := x j ((le_max_left _ _).trans a) p
  refine ⟨I,l,(norm_le_norm_sub_add _ _).trans (add_le_add ?_
    (b j ((le_max_right _ _).trans a) p))⟩
  rw [norm_sub_rev]
  exact (q I l).2 A P

def RetainedTests (S : CapScheme l τ k) := RegularTests (fun _ => RetainedControl S)

lemma retained_near (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (c : RetainedTests S) : NearCubes l k := by
  intro n r P
  obtain ⟨b,d,y⟩ := c n r P
  obtain ⟨W,w,e⟩ := S.returns n
  refine ⟨min b (min (min 1 V) (min 1 W)),
    lt_min d (lt_min (lt_min one_pos v) (lt_min one_pos w)),?_⟩
  intro M u F f h A z t
  simp only [lt_min_iff] at h
  have j := y M u F f (fun i => (h i).1) A z t
  have m := (retained_iff e a w f (fun i => lt_min_iff.mpr (h i).2.2)).mp j
  exact m.late.grid g v a f (fun i => lt_min_iff.mpr (h i).2.1) u

theorem retained_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∃ (S : CapScheme l τ k.natAbs) (T : CapScheme m τ k.natAbs),
      RetainedTests S → RetainedTests T →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := fixed_observation ht
  obtain ⟨B,w⟩ := actual_caps ht
  refine ⟨max L B,?_⟩
  intro l m o t a b e f r k
  obtain ⟨_,v,y⟩ := u l o a (max_lt_iff.mp e).1 k.natAbs
  obtain ⟨_,z,x⟩ := u m t b (max_lt_iff.mp f).1 k.natAbs
  obtain ⟨S⟩ := w l o a (max_lt_iff.mp e).2 k.natAbs
  obtain ⟨T⟩ := w m t b (max_lt_iff.mp f).2 k.natAbs
  exact ⟨S,T,fun c d _ _ p q =>
    (near_construction k p q (by omega) o (by omega) r).mpr
      ⟨retained_near y v (by omega) c,retained_near x z (by omega) d⟩⟩

#print axioms retained_iff
#print axioms retained_near
#print axioms retained_construction

end YMCS.Marked.XJ.Match.Compatible
