import FacetSquare
/-!
# Complex contractions on elementary faces, with conjugate copies across a cut
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

structure Tests (N : Shape) where
  fn : Place N → Field N → ℂ
  cont : ∀ e, Continuous (fn e)
  bound : ∀ e U, ‖fn e U‖ ≤ 1
  depends : ∀ e U V, agree e U V → fn e U = fn e V

namespace Tests

variable (F : Tests N) (c : Cut N)

def flip : Tests N where
  fn e U := conj (F.fn (c.reflectMark true e) (c.mirror U))
  cont _ := ((F.cont _).comp c.mirror_cont).star
  bound _ _ := by rw [RCLike.norm_conj]; exact F.bound _ _
  depends e U V a := congrArg _ (F.depends _ _ _ (reflect_agree c
    (by rw [c.reflectMark_twice]; exact a)))

def both : Tests N where
  fn e := if c.zone false true e then F.fn e else (F.flip c).fn e
  cont e := by split; exact F.cont _; exact (F.flip c).cont _
  bound e U := by split; exact F.bound _ _; exact (F.flip c).bound _ _
  depends e U V a := by split; exact F.depends _ _ _ a; exact (F.flip c).depends _ _ _ a

variable (s : Pattern N)

def use (U : Field N) (e : Place N) := if s e then F.fn e U else 1
def eval (U : Field N) := ∏ e, F.use s U e

lemma use_norm (U : Field N) (e : Place N) : ‖F.use s U e‖ ≤ 1 := by
  unfold use
  split
  · exact F.bound e U
  simp

lemma use_cont (e : Place N) : Continuous (fun U => F.use s U e) := by
  unfold use
  split
  · exact F.cont e
  exact continuous_const

lemma continuous : Continuous (F.eval s) :=
  continuous_finsetProd _ (fun e _ => F.use_cont s e)

lemma norm (U : Field N) : ‖F.eval s U‖ ≤ 1 := by
  rw [eval,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => F.use_norm s _ _)

lemma mirrored (e : Place N) (U : Field N) :
    conj ((F.flip c).use (s ∘ c.reflectMark true) (c.mirror U) e) =
    F.use s U (c.reflectMark true e) := by
  simp only [use,flip,c.mirror_twice,Function.comp_apply]
  split <;> simp

lemma wall (B U V : Field N) {e : Place N} (h : c.zone true true e) :
    F.use s (c.paste B U V) e = F.use s B e := by
  unfold use
  rw [F.depends e (c.paste B U V) B (support c h fun i x t => c.paste_wall B U V (x,i) t)]

lemma half (B U V : Field N) {e : Place N} (h : c.inner true e) :
    F.use s (c.paste B U V) e = F.use s (c.paste B U U) e := by
  unfold use
  rw [F.depends e (c.paste B U V) (c.paste B U U)
    (support c h.1 fun i x t => c.paste_near B U V U (x,i) t)]

#print axioms continuous
#print axioms norm
#print axioms mirrored
#print axioms wall
#print axioms half
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
