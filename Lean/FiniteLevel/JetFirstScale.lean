import JetFirstEstimate
/-!
# Backward estimates at smaller insertion weights on the same physical ladder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

def AllBack (r : Rule p) (X : Locations 2) (z m : ℝ) (Y : Field M → ℝ) (β : ℝ)
    (I : Laws M) := ∀ y : ℝ, 0 < y → y ≤ z → Back r X y m Y β I

namespace Layer
variable (w : Layer r X z ρ)

def lower {y : ℝ} (hy : 0 < y) (u : y ≤ z) : Layer r X y ρ :=
  ⟨w.M,w.β,w.ε,w.γ,w.ξ,w.Y,w.P,w.D,w.E,w.U,w.I,w.J,w.N,w.W,w.j,w.G,w.C,
    w.he,w.sq,w.hs,w.cut,w.src,w.common,w.lift,w.edge,w.prev,w.next,w.loss,w.pos,hy,w.floor,
    w.inside,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u w.fp.le)
      (mul_pos (by norm_num) r.decay).le).trans w.gap⟩

theorem backward_all (hm : 0 ≤ m) (h : AllBack r X z m w.D.output w.F w.whole) :
    AllBack r X z m w.Y w.β w.I :=
  fun y hy u => (w.lower hy u).backward hm (h y hy u)

variable (d : State r X z w.Y w.β)

theorem tight :
    ∃ e : State r X z w.D.output w.F, w.Follows d e ∧ PricedField (2*r.bond z w.F) e.ψ := by
  have h := r.threshold_floor.trans w.floor
  have u (i : Fin 2) := (w.step d).conditional_regular (d.regular i).1 (d.regular i).2
  choose φ reg cap run exactMean using fun i =>
    extend_raw (w.means_run d i) h (r.leaf_pos w.hz w.floor) (u i).1 (u i).2
  obtain ⟨m,g⟩ := (w.old d).combined_regular
  obtain ⟨ψ,v,t,k,y,b⟩ := extend_centered (w.connected_run d) h (r.bond_pos w.hz w.floor) m g
  exact ⟨⟨φ,ψ,reg,v,y,run,k,fun i => (cap i).relax (Rule.cap_leaf w.hz w.floor),
    t.relax (Rule.cap_bond w.hz w.floor)⟩,⟨exactMean,b⟩,t⟩

#print axioms backward_all
#print axioms tight
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
