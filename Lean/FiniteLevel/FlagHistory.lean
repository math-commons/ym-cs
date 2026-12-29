import FlagOperators
/-!
# The entire limiting law transfers through volume-uniform edits on the same subsequence
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

variable {I : Type} {G : Time.Grid I} {f : Filter I} {l : ℕ} {S : Time.Grid.Data}
variable (C : ∀ j, ℕ → Spatial (G.box j)) (c : Tendsto G.beta f atTop)
    (z : ∀ᶠ j in f, EvenBox (G.box j)) (h : G.Equivalent f C)

include c z h in
theorem history (w : Tape ℝ) (p : I → ℝ → ℤ) (L : ∀ j, List (Layer (G.box j) 2)) :
    Tendsto (fun j =>
      expectation (G.beta j) k (Layer.eval (films (G.loops j) (retime (p j) w) ++ L j)) -
      expectation (G.beta j) k (Layer.eval (films (C j) (retime (p j) w) ++ L j))) f (𝓝 0) := by
  induction w generalizing L with
  | nil =>
    simp only [films,retime,List.map_nil,List.nil_append,sub_self]
    exact tendsto_const_nhds
  | cons x w ih =>
    obtain ⟨r,y,b⟩ := h x.2
    let t := fun j => ((p j x.1:ℤ):Stamp (G.box j))
    let D := fun j => insertion (C j x.2) (t j)
    have d := Detour.reroute (k:=k) c z (A:=fun j => G.loops j x.2) (B:=fun j => C j x.2)
      y b t (fun j => films (G.loops j) (retime (p j) w) ++ L j)
    have e := d.add (ih fun j => D j::L j)
    rw [zero_add] at e
    refine e.congr fun j => ?_
    rw [← Time.Grid.independence_swap _ _ (D j),← Time.Grid.independence_swap _ _ (D j)]
    exact sub_add_sub_cancel _ _ _

include c z h in
theorem modify (w : Tape ℝ) (p : I → ℝ → ℤ) :
    Tendsto (fun j =>
      expectation (G.beta j) k (read (G.loops j) (retime (p j) w)) -
      expectation (G.beta j) k (read (C j) (retime (p j) w))) f (𝓝 0) := by
  simpa only [Time.read,List.append_nil] using history (k:=k) C c z h w p (fun _ => [])

include c h in
theorem same (b : G.HasLimit f l S) : (G.change C).HasLimit f l S := by
  refine ⟨⟨b.grows.even,b.grows.thermal,b.grows.pos,b.grows.fine,b.grows.long⟩,fun w => ?_⟩
  have y := (b.all w).sub (modify (k:=l) C c b.grows.even h w G.round)
  rw [sub_zero] at y
  exact y.congr fun j => sub_sub_cancel _ _

#print axioms history
#print axioms modify
#print axioms same

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
