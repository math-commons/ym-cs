import ReadMesh

/-!
# A finite set of measurements implying a nonzero gapped theory
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}

lemma square_of_start (u : Start Z₀ d n J ε) (p : 0 < ε) :
    SquareAt (reduced (Stress.rect Z₀) d) (unitSize n) (squareRate (unitSize n) ε) := by
  have h := u.pos
  have b : ε ≤ 1/14 := by linarith only [u.small]
  refine ⟨h,square_rate_pos h p b,u.start.trans b,u.start.trans ?_⟩
  rw [squareRate,neg_mul,div_mul_cancel₀ _ h.ne',exp_neg,exp_log (by positivity),inv_div]
  exact le_of_eq (by ring)

theorem Pass.ranked (f : Replicas.Profile l Z₀) (a : Trace (reduced (Stress.rect Z₀) d))
    (r : 0 < d) (q : 0 < n) (j : 1 ≤ J) (o : 129*(d:ℝ)/128 ≤ J^8)
    (p : 0 < ε) (h : ε ≤ 1/64) (k : J^3*ε ≤ 1/56) (v : Pass l d n J ε) :
    Ranked l d (squareRate (unitSize n) ε) ∧ Survives l := by
  obtain ⟨x,y⟩ := v.limit f r
  have u : Start Z₀ d n J ε := ⟨a,r,q,j,o,p.le,h,k,x⟩
  have w := square_of_start u p
  have m := w.rate
  have g := restore_full r (w.fast a (half_pos m) (half_lt_self m))
  have s : Scalar l d := ⟨_,_,d,_,f,r,le_rfl,half_pos m,g⟩
  exact ⟨certify_rank f r m (fun _ b z => restore_full r (w.fast a b z)),y.survives f s u⟩

def Budget (l n : ℕ) (ε : ℝ) :=
  0 < n ∧ 0 < ε ∧ ε ≤ 1/64 ∧ Pass l 1 n (51/50) ε

theorem Budget.nontrivial (v : Budget l n ε) :
    Certified l (squareRate (unitSize n) ε) ∧ Survives l := by
  obtain ⟨Z,r,f⟩ := Stress.actual (l:ℤ)
  obtain ⟨q,p,b,g⟩ := v
  obtain ⟨h,w⟩ := g.limit f one_pos
  have i : reduced (Stress.rect Z) 1 = Stress.rect Z := by
    funext x y z
    simp [reduced]
  have u : Start Z 1 n (51/50) ε :=
    ⟨by rw [i];exact r.trace,one_pos,q,by norm_num,by norm_num,p.le,b,
      by linarith only [b],h⟩
  have k := square_of_start u p
  rw [i] at k
  have c := k.certify r f
  exact ⟨c,w.survives f c.2.1 u⟩

theorem paired (f : Replicas.Profile l Z₀) (a : Stress.Regular Z₀)
    (c : Copies (Stress.rect Z₀) 2) (q : 0 < n) (p : 0 < ε) (h : ε ≤ 1/80)
    (v : Pass l 2 n (9/8) ε) :
    Ranked l 2 (squareRate (unitSize n) ε) ∧ Survives l :=
  v.ranked f (c.trace (by decide) a.trace) (by decide) q (by norm_num) (by norm_num)
    p (by linarith only [h]) (by linarith only [h])

#print axioms square_of_start
#print axioms Pass.ranked
#print axioms Budget.nontrivial
#print axioms paired

end YMCS.Marked.InfiniteBox.FiniteRead
