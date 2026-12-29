import LinkInsertion

/-!
# Fixed-torus limit from one-grid shifted moments on the retained law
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

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}

open YMCS.Ward.Path
variable {δ : ℝ}

open YMCS.MarkedIntegral (Bounded)
variable {φ ψ : Fin n → Field M → ℂ}


def ShiftControl (S : CapScheme l τ k) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ (B : ℝ) (e : ℕ → ℝ) (J : ℕ), 0 ≤ B ∧ (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ᶠ u in band F, ∀ j : ℕ, J ≤ j → j < u.2 →
      ∃ I, atLevel S M u j I ∧
        ShiftEstimate (I.inner S.setup.r₀) (u.1*l.val^j) τ A P B (e j)

def ShiftTests (S : CapScheme l τ k) := RegularTests (fun _ => ShiftControl S)

lemma ShiftControl.retained (h : 1 < l.val) (v : 0 < V)
    (r : ReturnsWords S.setup S.rate S.bound S.saving n V) (f : 0 < F)
    (y : ∀ i, periods M F i < min 1 V) (z : (periods M F,A) ∈ separated n)
    (w : ShiftControl S M A P F) : RetainedControl S M A P F := by
  obtain ⟨B,e,J,b,p,q,t⟩ := w
  obtain ⟨_,K,_,c⟩ := cap_levels (S:=S) r h v f y
  obtain ⟨T,g⟩ := eventually_atTop.mp (grids_apart h f z)
  refine ⟨fun j => (n:ℝ)*(2^n*B^n)*e j,max J (max K T),q.mul_left _,?_⟩
  filter_upwards [t,c] with u a m j i x
  obtain ⟨I,d,l⟩ := a j (by omega) x
  have o := ((m j (by omega) x).2 I d).1
  exact ⟨I,d,shift_price o (g j (by omega)) b (p j) l⟩

lemma ShiftTests.retained (a : 1 < l.val) (c : ShiftTests S) : RetainedTests S := by
  intro n r P
  obtain ⟨b,d,y⟩ := c n r P
  obtain ⟨W,w,e⟩ := S.returns n
  refine ⟨min b (min 1 W),lt_min d (lt_min one_pos w),?_⟩
  intro M u F f h A z t
  exact (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z t).retained a w e f
    (fun i => (lt_min_iff.mp (h i)).2) z

theorem shifted_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∃ (S : CapScheme l τ k.natAbs) (T : CapScheme m τ k.natAbs),
      ShiftTests S → ShiftTests T →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := retained_construction ht
  refine ⟨L,?_⟩
  intro l m o t a b e f r k
  obtain ⟨S,T,w⟩ := u l m o t a b e f r k
  exact ⟨S,T,fun c d => w (c.retained (by omega)) (d.retained (by omega))⟩

#print axioms ShiftControl.retained
#print axioms ShiftTests.retained
#print axioms shifted_construction

end YMCS.Marked.XJ.Match.Compatible
