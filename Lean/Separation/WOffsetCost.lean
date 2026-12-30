import WOffsetPair
/-! Uncut contact bound for two equal-side loops with arbitrary spatial displacement. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {θ : ℝ}

def major (θ : ℝ) (S s : ℕ) := 20 * Real.exp θ * zoom S s ^ θ

lemma major_nonneg (θ : ℝ) (S s : ℕ) : 0 ≤ major θ S s := by
  unfold major zoom; positivity

structure Priced (N : Shape) (β : ℝ) (k a : ℕ) (θ : ℝ) : Prop where
  box : EvenBox N
  inv : 1 ≤ β
  live : shapeMean β k (boxSquare N a).toContour ≠ 0
  cool : Cool (N 2).val θ (normAt β k (boxSquare N a))

lemma priced_later {I : Type} {f : Filter I} {M : I → Shape} {b : I → ℝ} {a : I → ℕ}
    (d : OpenData M b k (fun i => boxSquare _ (a i)) θ f) :
    ∀ᶠ i in f, Priced (M i) (b i) k (a i) θ := by
  filter_upwards [d.legal,d.prices.cool] with i v w
  exact ⟨v.1,v.2.1,v.2.2,w⟩

def base (x : Site N) : Plane.Base N := (x 0,x 1)

lemma sites_pair (x y : Site N) (u : ℤ) (e : x 2 - y 2 = (u:Stamp N)) :
    positions β k a b x y =
      across β k (atPlace (base x-base y) a) (boxSquare N b) u := by
  have q : x-y = Plane.join (base x-base y) (u:Stamp N) := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact e
  rw [pinned,q,from_pair]

theorem Priced.contact (d : Priced N β k a θ) (x y : Site N) (s : ℕ)
    (bound : 2*s ≤ (N 2).val) (e : x 2 - y 2 = (s:Stamp N)) :
    ‖positions β k a a x y‖ ≤ major θ (N 2).val s := by
  rw [sites_pair x y (s:ℤ) (by simpa using e)]
  let v := base x - base y
  let C := fun t : ℕ => if t = 0 then atPlace v a else boxSquare N a
  have A : C 0 = atPlace v a := rfl
  have D : C 1 = boxSquare N a := rfl
  have q := d.cool.near s bound
  have s₀ := (N 2).pos
  apply mixed_abs (D:=C) (p:=0) (q:=1) d.box d.inv _ _ (by omega) (by omega)
  · rw [A,normAt_placed d.box d.inv]
    exact q
  · rw [D];exact q
  · rw [A,placed_mean];exact d.live
  · rw [D];exact d.live

lemma Priced.distance (d : Priced N β k a θ) {m : ℕ} (x y : Site N) (i j : Fin m)
    (bound : 2*(m-1) ≤ (N 2).val)
    (e : x 2 - y 2 = (i.val:Stamp N) - (j.val:Stamp N)) :
    ‖positions β k a a x y‖ ≤ major θ (N 2).val (delay i j) := by
  have lo : 2*delay i j ≤ (N 2).val := by unfold delay;omega
  rcases le_total j.val i.val with h|h
  · apply d.contact x y _ lo
    rw [e,delay,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  rw [reverse_pair]
  apply d.contact y x _ lo
  rw [← neg_sub,e,neg_sub,delay,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]

#print axioms Priced.distance

end YMCS.Torus.WilsonLoop.Time.Separation
