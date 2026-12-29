import FiveHeat

/-! Propagation of a corner cap by convexity. Reflection gives the converse
bound with one factor two per free coordinate. Only cyclic symmetry is used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

abbrev band := Set.Icc (1:ℝ) 3

def edge (a : ℝ) := a = 1 ∨ a = 3

structure Curved (G : Box) : Prop where
  turn : ∀ {t x y : ℝ}, t ∈ band → x ∈ band → y ∈ band → G t x y = G y t x
  line : ∀ {x y : ℝ}, x ∈ band → y ∈ band →
    ConvexOn ℝ (Set.Ioi 0) (fun t => G t x y)

def Corners (G : Box) (e : ℝ) :=
  G 1 1 1 ≤ e ∧ G 1 1 3 ≤ e ∧ G 1 3 3 ≤ e ∧ G 3 3 3 ≤ e

variable {F G : Box} {t x y e : ℝ}

lemma pos (h : t ∈ band) : 0 < t := one_pos.trans_le h.1
lemma b1 : (1:ℝ) ∈ band := ⟨le_rfl,by norm_num⟩
lemma b2 : (2:ℝ) ∈ band := ⟨by norm_num,by norm_num⟩
lemma b3 : (3:ℝ) ∈ band := ⟨by norm_num,le_rfl⟩
lemma edge.live (v : edge t) : t ∈ band := by rcases v with rfl|rfl; exact b1; exact b3

lemma Trace.curved (w : Trace F) : Curved F :=
  ⟨fun a b c => w.turn (pos a) (pos b) (pos c),
    fun b c => w.convex (pos b) (pos c)⟩

lemma Curved.corner (w : Curved G) (a : Corners G e) (p : edge t) (q : edge x) (r : edge y) :
    G t x y ≤ e := by
  rcases a with ⟨a,b,c,d⟩
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;>
    linarith only [a,b,c,d,w.turn b1 b1 b3,w.turn b3 b1 b1,w.turn b1 b3 b3,w.turn b3 b1 b3]

lemma Curved.slide_cap (w : Curved G) (p : t ∈ band) (q : x ∈ band) (r : y ∈ band)
    (ends : ∀ a, edge a → G a x y ≤ e) : G t x y ≤ e := by
  have u : 0 ≤ (3-t)/2 := by linarith [p.2]
  have v : 0 ≤ (t-1)/2 := by linarith [p.1]
  have m := (w.line q r).2 (show (1:ℝ) ∈ Set.Ioi 0 from pos b1)
    (show (3:ℝ) ∈ Set.Ioi 0 from pos b3) u v (by ring)
  simp only [smul_eq_mul] at m
  rw [show (3-t)/2*1+(t-1)/2*3 = t by ring] at m
  refine m.trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (ends _ (.inl rfl)) u)
    (mul_le_mul_of_nonneg_left (ends _ (.inr rfl)) v)).trans_eq (by ring)

theorem Curved.cap (w : Curved G) (a : Corners G e)
    (p : t ∈ band) (q : x ∈ band) (r : y ∈ band) : G t x y ≤ e := by
  apply w.slide_cap p q r
  intro i hi
  rw [w.turn hi.live q r]
  apply w.slide_cap r hi.live q
  intro j hj
  rw [w.turn hj.live hi.live q]
  exact w.slide_cap q hj.live hi.live fun _ hk => w.corner a hk hj hi

lemma Curved.mid (w : Curved G) (q : x ∈ band) (r : y ∈ band)
    {u v : ℝ} (a : u ∈ band) (b : v ∈ band) (h : u+v = 4) :
    2*G 2 x y ≤ G u x y + G v x y := by
  have m := (w.line q r).2 (show u ∈ Set.Ioi 0 from pos a)
    (show v ∈ Set.Ioi 0 from pos b) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at m
  rw [show 1/2*u + 1/2*v = 2 by linarith only [h]] at m
  linarith only [m]

lemma Curved.reflect (w : Curved G) (a : Corners G e)
    (p : t ∈ band) (q : x ∈ band) (r : y ∈ band) : 2*G 2 x y - e ≤ G t x y := by
  have f : 4-t ∈ band := ⟨by linarith [p.2],by linarith [p.1]⟩
  linarith only [w.mid q r p f (by ring),w.cap a f q r]

theorem Curved.slice (w : Curved G) (a : Corners G e)
    (q : x ∈ band) (r : y ∈ band) : 4*G 2 2 2 - 3*e ≤ G 2 x y := by
  linarith only [w.turn b2 q r,w.reflect a r b2 q,w.turn b2 b2 q,w.reflect a q b2 b2]

theorem Curved.lower (w : Curved G) (a : Corners G e)
    (p : t ∈ band) (q : x ∈ band) (r : y ∈ band) : 8*G 2 2 2 - 7*e ≤ G t x y := by
  linarith only [w.slice a q r,w.reflect a p q r]

end YMCS.Five
end
