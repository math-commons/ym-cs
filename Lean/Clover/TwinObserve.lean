import TwinScreen
/-!
# Sharp comparison on aligned observed fields
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Observed
variable (D : Factor) (T : Field M → Field N) (β : ℝ)
section
variable (c : Cut N) (d : Cut M)
  (f : ∀ B U V, both T (splice d B U V) = splice c (both T B) (both T U) (both T V))
include f
lemma local_split (s : Pattern N) (B U V : Both M) :
    tested D T β s (splice d B U V) = ((seam d β B * wall D c s (both T B) : ℝ) : ℂ) *
      (side D T β c d s B U * conj (side D T β c d (s ∘ c.reflectMark false) B V)) := by
  rw [tested,f,split_all]
  simp only [splice,WilsonLoop.Time.gauge_split, side,seam, Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
  ring

lemma reflected_split (s : Pattern N) (B U V : Both M) :
    tested D T β (c.copy false true s) (splice d B U V) = (seam d β B:ℂ) *
      (side D T β c d s B U * conj (side D T β c d s B V)) := by
  rw [tested,f,duplicate]
  simp only [splice,WilsonLoop.Time.gauge_split,side,seam, Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
  ring

end

variable (k : ℤ)
def scoreAt (s : Pattern N) := ‖integralC k (tested D T β s)‖

lemma reflected (t : Preserves T) (c : Cut N) (s : Pattern N) :
    2 * scoreAt D T β k s ≤ scoreAt D T β k (c.copy false true s) +
      scoreAt D T β k (c.copy false true (s ∘ c.reflectMark false)) := by
  obtain ⟨d,f⟩ := t.paste c
  refine comparisonC d k (tested_cont D T β t.1 s) (tested_cont _ _ _ t.1 _) (tested_cont _ _ _ t.1 _) fun B =>
    ⟨_,_,_,_,side_cont D T β t.1 c d s B,side_cont D T β t.1 c d (s ∘ c.reflectMark false) B,
      seam_bound D T β c d s B,local_split D T β c d f s B,reflected_split D T β c d f s B,
      reflected_split D T β c d f _ B⟩

theorem remove (t₀ : Preserves T) (d : EvenBox N) (s : Pattern N) :
    scoreAt D T β k s ≤ scoreAt D T β k (fun _ : Place N => false) := by
  obtain ⟨t,m,u⟩ := least_max (scoreAt (N:=N) D T β k)
  suffices h : t = fun _ => false by
    simpa only [h] using m s
  funext e
  by_contra r
  have a' : t e = true := Bool.eq_true_of_not_eq_false r
  obtain ⟨c,b⟩ := link_wall d e
  obtain ⟨x,y⟩ := stable m (reflected D T β k t₀ c t)
  have q := c.drop_count a' b
  have := u _ x
  have := u _ y
  omega

def two (s : Pattern N) :=
  ∫ W, (∫ V, (all D s (both T (V,W)):ℂ) * density β k V ∂prior M) * conj (density β k W) ∂prior M

lemma two_eq (t₀ : Continuous T) (s : Pattern N) : two D T β k s = integralC k (tested D T β s) := by
  have t : Integrable (fun p => detPair k p * tested D T β s p) (law M) :=
    ((det_cont k).mul (tested_cont D T β t₀ s)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integralC, integral_prod_symm _ t,two]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [detPair,tested,density,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

theorem products (t₀ : Preserves T) (d : EvenBox N) (s : Pattern N) :
    ‖two D T β k s‖ ≤ ‖Z M β k‖ ^ 2 := by
  rw [two_eq _ _ _ _ t₀.1]
  refine (remove D T β k t₀ d s).trans_eq ?_
  rw [scoreAt,← two_eq _ _ _ _ t₀.1]
  simp only [two, all, linked,Bool.false_eq_true,↓reduceIte,prod_const_one,Complex.ofReal_one,
    one_mul,integral_const_mul, integral_conj,norm_mul,RCLike.norm_conj,Z,sq]


#print axioms products
end Observed

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
