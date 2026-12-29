import PacketControl

/-!
# Construction criterion by transporting single insertions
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

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

def PacketTests (S : LadderScheme l τ k) := RegularTests (fun _ => PacketControl S)

lemma PacketTests.near (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (c : PacketTests S₀) : NearCubes l k := by
  intro n r P
  obtain ⟨b,d,y⟩ := c n r P
  refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
  intro M u F f h A z t
  exact ((y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z t).step a f z).late.grid
    g v a f (fun i => (lt_min_iff.mp (h i)).2) u

theorem packet_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∃ (S : LadderScheme l τ k.natAbs) (T : LadderScheme m τ k.natAbs),
      PacketTests S → PacketTests T →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := fixed_observation ht
  obtain ⟨B,w⟩ := actual_ladders ht
  refine ⟨max L B,?_⟩
  intro l m o t a b e f r k
  obtain ⟨_,v,y⟩ := u l o a (max_lt_iff.mp e).1 k.natAbs
  obtain ⟨_,z,x⟩ := u m t b (max_lt_iff.mp f).1 k.natAbs
  obtain ⟨S⟩ := w l o a (max_lt_iff.mp e).2 k.natAbs
  obtain ⟨T⟩ := w m t b (max_lt_iff.mp f).2 k.natAbs
  exact ⟨S,T,fun c d _ _ p q =>
    (near_construction k p q (by omega) o (by omega) r).mpr
      ⟨c.near y v (by omega),d.near x z (by omega)⟩⟩

def OpenTransport (S : LadderScheme l τ k) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label,
    ∃ (ε b : ℝ), 0 < ε ∧ 0 < b ∧ ∀ M : Shape, (∀ i, 2 ≤ (M i).val) →
    ∀ F : ℝ, 0 < F → (∀ i, periods M F i < b) → ∀ A : Locations n,
    (periods M F,A) ∈ separated n → Balanced (periods M F,A) →
    ∃ B : ℝ, ∀ D : Allowance S, Available S M A F ε B D →
      ∃ (κ G₀ : ℝ) (J : ℕ), 1 ≤ κ ∧ 1 ≤ G₀ ∧
      ∀ᶠ u in band F, ∀ j, J ≤ j → j < u.2 → Passes D κ G₀ M A P u j

lemma OpenTransport.tests (e : 1 < l.val) (x : OpenTransport S₀) : PacketTests S₀ := by
  intro n h P
  obtain ⟨ε,b,y,t,w⟩ := x n h P
  obtain ⟨r,g,q⟩ := offers S₀ e n y
  refine ⟨min b r,lt_min t g,?_⟩
  intro M a F f p A z s
  obtain ⟨B,d⟩ := w M a F f (fun i => (lt_min_iff.mp (p i)).1) A z s
  obtain ⟨D,l⟩ := q M A F f (fun i => (lt_min_iff.mp (p i)).2) s B
  obtain ⟨κ,G₀,J,v,o,u⟩ := d D l
  exact ⟨D,κ,G₀,J,v,o,l.2.2.and u⟩

#print axioms PacketTests.near
#print axioms packet_construction
#print axioms OpenTransport.tests

end YMCS.Marked.XJ.Match.Compatible
