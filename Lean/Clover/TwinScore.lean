import TwinWall
/-!
# Every product of reversible link couplings loses to the empty product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

variable (D : Factor) (β : ℝ) (k : ℤ)
def value (s : Pattern N) := ‖integralC k (full D β s)‖

lemma reflected (c : Cut N) (s : Pattern N) :
    2 * value D β k s ≤ value D β k (c.copy false true s) +
      value D β k (c.copy false true (s ∘ c.reflectMark false)) := by
  refine comparisonC c k (full_cont D β s) (full_cont _ _ _) (full_cont _ _ _) fun B =>
    ⟨_,_,_,_,piece_cont D c β s B,piece_cont D c β (s ∘ c.reflectMark false) B,
      boundary_bound D c β s B,local_split D c β s B,reflected_split D c β s B,
      reflected_split D c β _ B⟩

theorem remove (d : EvenBox N) (s : Pattern N) :
    value D β k s ≤ value D β k (fun _ : Place N => false) := by
  obtain ⟨t,m,u⟩ := least_max (value (N:=N) D β k)
  suffices h : t = fun _ => false by
    simpa only [h] using m s
  funext e
  by_contra r
  have a' : t e = true := Bool.eq_true_of_not_eq_false r
  obtain ⟨c,b⟩ := link_wall d e
  obtain ⟨x,y⟩ := stable m (reflected D β k c t)
  have q := c.drop_count a' b
  have := u _ x
  have := u _ y
  omega

def couple (s : Pattern N) :=
  ∫ W, (∫ V, (all D s (V,W):ℂ) * density β k V ∂prior N) * conj (density β k W) ∂prior N

lemma couple_eq (s : Pattern N) : couple D β k s = integralC k (full D β s) := by
  have t : Integrable (fun p => detPair k p * full D β s p) (law N) :=
    ((det_cont k).mul (full_cont D β s)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integralC, integral_prod_symm _ t,couple]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [detPair,full,density,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

theorem products (d : EvenBox N) (s : Pattern N) :
    ‖couple D β k s‖ ≤ ‖Z N β k‖ ^ 2 := by
  rw [couple_eq]
  refine (remove D β k d s).trans_eq ?_
  rw [value,← couple_eq]
  simp only [couple, all, linked,Bool.false_eq_true,↓reduceIte,prod_const_one,Complex.ofReal_one,
    one_mul,integral_const_mul, integral_conj,norm_mul,RCLike.norm_conj,Z,sq]

#print axioms products

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
