import TightCube

/-!
# Propagating saturation of each reflected subcube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : Span}

lemma grow_join (t : Front T) (g : Ready P c w) (y : Ready P d w) (e : d.edge w = c.edge w + 1 + pad c d w)
    (b₀ : 0 ≤ H) (h : free_toll l a b c d w ≤ J) :
    free_reading l P a b d H (Board.join T T) w ≤
      (free_reading l P a b c H T w + √(J*(free_reading l P a b c H (Board.join T T) w -
        (free_reading l P a b c H T w)^2)))^2 := by
  have u (j) : Together (a:=slots a.edge w) (b:=slots b.edge w) (r:=c.edge w) (t:=d.edge w)
      (nodes (free_dim3 w a b c) w P j) (nodes (free_dim3 w a b d) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (y.top a b j).symm⟩
  have z := free_relative_square t g l a b 1
  simp only [free_reading,one_pow,one_mul] at z
  simp only [free_reading,twice_card t,pow_mul]
  exact extend_number (pow_nonneg b₀ T.card) h (norm_nonneg _) (sub_nonneg.mpr z)
    (reflect_center e u (g.margin a b) t w l P.labels)

lemma grow_corner (t : Front T) (h : ∀ᶠ i in U, Free.Fits (A i) c ∧ 0 < D i) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (m₀ : FreeSharp U l A a b c D T)
    (p₀ : FreeSharp U l A a b c D (Board.join T T)) : FreeSharp U l A a b d D (Board.join T T) := by
  obtain ⟨J,_,k⟩ := finite_toll f a b v
  have low := m₀.transport f t v (h.mono fun _ k => k.1) p₀
  unfold FreeSharp at *
  have tt := low.pow 2
  have bb := (m₀.add ((p₀.sub (m₀.pow 2)).const_mul (J^8)).sqrt).pow 2
  rw [one_pow] at tt
  rw [one_pow,sub_self,mul_zero,sqrt_zero,add_zero,one_pow] at bb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tt bb
    (eventually_curry_iff.mpr ?_) (eventually_curry_iff.mpr ?_)
  · filter_upwards [(h.mono fun _ k => k.1)] with i g
    filter_upwards [(g.mono v.le).safe] with w s
    exact free_relative_square t s l a b (D i)
  filter_upwards [h] with i g
  filter_upwards [g.1.safe,(g.1.mono v.le).safe,pad_eq v,k] with w s p e₀ j
  exact grow_join t s p e₀ g.2.le j

#print axioms grow_join
#print axioms grow_corner

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
