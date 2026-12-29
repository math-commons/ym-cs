import LoopTimeStable
/-!
# A common time-dependent law for all equivalent families of contours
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open MomentCap

def change (G : Grid I) (C : ∀ j, ℕ → Spatial (G.box j)) : Grid I := {G with loops := C}

variable (C : ∀ j, ℕ → Spatial (G.box j)) {m : ℕ} {k : ℤ}

def Equivalent (G : Grid I) (f : Filter I) (C : ∀ j, ℕ → Spatial (G.box j)) :=
  ∀ i, ∃ r, (∀ᶠ j in f, Average.Between (G.loops j i) (C j i) (r j)) ∧ SmallCost G.beta f r

lemma independence_swap (β : ℝ) (k : ℤ) (a : Layer N 2) (u v : List (Layer N 2)) :
    expectation β k (Layer.eval (a::(u++v))) =
      expectation β k (Layer.eval (u++(a::v))) := by
  apply congrArg (expectation _ _)
  funext U
  rw [Layer.cons,Layer.append,Layer.append,Layer.cons,mul_left_comm]

variable (c : Tendsto G.beta f atTop)
    (a : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) k m m) (h : G.Equivalent f C)

include c a h in
theorem spectators (w : Tape ℝ) (p : I → ℝ → ℤ) (L : ∀ j, List (Layer (G.box j) 2)) :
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
    have d := detour c a (A:=fun j => G.loops j x.2) (B:=fun j => C j x.2)
      y b t (fun j => films (G.loops j) (retime (p j) w) ++ L j)
    have e := d.add (ih fun j => D j::L j)
    rw [zero_add] at e
    refine e.congr fun j => ?_
    rw [← independence_swap _ _ (D j),← independence_swap _ _ (D j)]
    exact sub_add_sub_cancel _ _ _

include c a h in
theorem modify (w : Tape ℝ) (p : I → ℝ → ℤ) :
    Tendsto (fun j =>
      expectation (G.beta j) k (read (G.loops j) (retime (p j) w)) -
      expectation (G.beta j) k (read (C j) (retime (p j) w))) f (𝓝 0) := by
  simpa only [read,List.append_nil] using spectators C c a h w p (fun _ => [])

theorem HasLimit.change (b : G.HasLimit f l S)
    (c : Tendsto G.beta f atTop)
    (a : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m)
    (h : G.Equivalent f C) : (G.change C).HasLimit f l S := by
  refine ⟨⟨b.grows.even,b.grows.thermal,b.grows.pos,b.grows.fine,b.grows.long⟩,fun w => ?_⟩
  have z := (b.all w).sub (modify C c a h w G.round)
  rw [sub_zero] at z
  exact z.congr fun j => sub_sub_cancel _ _

theorem HasLimit.screen (b : G.HasLimit f l S) (t : G.Tracks f p w)
    (c : Tendsto G.beta f atTop)
    (a : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    Tendsto (fun j => regular (G.beta j) l (radiusAt m (G.beta j))
      (read (G.loops j) (retime (p j) w))) f (𝓝 (S w)) := by
  have v : Tendsto (fun j => regular (G.beta j) l (radiusAt m (G.beta j))
      (read (G.loops j) (retime (p j) w)) - G.sample l p w j) f (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (a.mono fun _ h => h.estimate _) ((charge_small m).comp c)
  simpa only [sub_add_cancel,zero_add] using v.add (b.sample t)

end Grid

#print axioms Grid.independence_swap
#print axioms Grid.spectators
#print axioms Grid.modify
#print axioms Grid.HasLimit.change
#print axioms Grid.HasLimit.screen

end YMCS.Torus.WilsonLoop.Time
