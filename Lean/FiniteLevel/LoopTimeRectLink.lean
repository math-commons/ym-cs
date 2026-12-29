import LoopTimeRectLimit
/-!
# The short mixed link-reflection norm remains bounded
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle

open Corridor (Cutoff doubled_test)
open Chains (Chain Delay)
variable {v : Local} {s : ℝ≥0} {r : ℕ}
variable (h : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

variable {i : Box} {f : Obs i} {q m d : ℤ} {M : ℝ}

lemma site_link (l : ℕ) (p : Continuous f) :
    site l i f (tr 1 f) = finite l i f f := by
  rw [site_right _ _ p (tr_cont _ p)]
  have k : (fun U => tr 1 f (shiftBy (-1) U)) = tr (-1) (tr 1 f) := by
    funext U
    simp only [tr,Int.cast_neg,Int.cast_one]
  rw [k,tr_tr,neg_add_cancel,tr_zero]

lemma Frame.link (a : Frame l f q m M) (D : ℕ → Spatial i.shape) {w : Tape ℤ}
    (v : Fits w d) (r : 0 ≤ d) (s : d+1 ≤ q) :
    |(finite l i (tr d (read D w * f)) (tr d (read D w * f))).re| ≤ M := by
  have y : Fits w (d+1) := fun x p => by
    have t := v x p
    exact ⟨by omega,t.2⟩
  let g := tr d (read D w * f)
  have k : Safe g := a.move_safe D v r (by omega)
  have p := XJ.form i.split (InfiniteBox.held i.mesh) l (fun _ : Unit => g) (fun _ => k)
  have z : 0 ≤ (finite l i g g).re := (Complex.nonneg_iff.mp (LinkRP.diag_pos p ())).1
  rw [abs_of_nonneg z,← site_link _ k.1]
  have u₁ : tr 1 g = tr (d+1) (read D w * f) := by unfold g; rw [tr_tr,add_comm]
  have t : Safe (tr 1 g) := u₁ ▸ a.move_safe D y (by omega) s
  have b := bound_pair l a.hot k t
  have j : sq l (tr 1 g) ≤ M := u₁ ▸ a.bound D y (by omega) s
  have h₁ : sq l g ≤ M := a.bound D v r (by omega)
  change value l (flip g * tr 1 g) ≤ M
  linarith only [b,j,h₁]

include h e b in
theorem short_link (x : Chain u) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in (u : Filter Index), ∀ p : 0 < i.1,
      ∀ D : ℕ → Spatial (brief i p).shape,
        let g := tr (i:=brief i p) (x.delay.tick i) (read D (x.tape i) * evaluate x.final l (brief i p))
        |(finite l (brief i p) g g).re| ≤ M := by
  obtain ⟨_,M,k,t⟩ := frame h e b x.final
  refine ⟨M,k,?_⟩
  filter_upwards [t,x.valid,x.delay.nonneg,quarter_date b x.delay] with i a f d y p D
  exact (a p).link D f d (y p)

end Rectangle
end Mixed

#print axioms Mixed.Rectangle.site_link
#print axioms Mixed.Rectangle.Frame.link
#print axioms Mixed.Rectangle.short_link

end YMCS.Torus.WilsonLoop.Time
