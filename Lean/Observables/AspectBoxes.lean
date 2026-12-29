import AspectChord

/-!
# Control all nearby ordered changes of rectangular shape from one long box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}

lemma rotate (h : Trace F) (p : 1 ≤ t) (i : 1 ≤ x) (j : 1 ≤ y) :
    diff F K t x y = diff F K y t x :=
  excess_turn h (one_pos.trans_le p) (one_pos.trans_le i) (one_pos.trans_le j)

lemma near (h : Trace F) (r : 6 ≤ K) (i : 1 ≤ t) (j : 1 ≤ x) (k : 1 ≤ y)
    (a : t ≤ u) (b : x ≤ v) (c : y ≤ w) (p : u ≤ 3) (q : v ≤ 3) (z : w ≤ 3) :
    diff F K u v w ≤ diff F K t x y + 108*cost F K := by
  have l := near_line h r j k (b.trans q) (c.trans z) i a p
  have m := near_line h r (i.trans a) j p (b.trans q) k c z
  have n := near_line h r (k.trans c) (i.trans a) z p j b q
  have e := rotate (K:=K) h (i.trans a) (j.trans b) (k.trans c)
  have f := rotate (K:=K) h (k.trans c) (i.trans a) (j.trans b)
  have g := rotate (K:=K) h (k.trans c) (i.trans a) j
  have d := rotate (K:=K) h (i.trans a) j k
  linarith only [l,m,n,e,f,g,d]

lemma triple (h : Trace F) (r : 6 ≤ K) :
    diff F K 3 3 3 ≤ start F K + 108*cost F K :=
  near h r le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl

lemma deficit (h : Trace F) (r : 6 ≤ K) :
    delta F ≤ start F K - diff F K 3 3 3 + 216*cost F K := by
  have b := near h r le_rfl le_rfl le_rfl le_rfl le_rfl
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num) (by norm_num) le_rfl
  have c := near h r le_rfl le_rfl le_rfl le_rfl
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 3) (by norm_num) le_rfl le_rfl
  have w := near h r (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (2:ℝ) ≤ 3) le_rfl le_rfl le_rfl
  have y := triple h r
  have p := cost_nn h (by linarith : 1 ≤ K)
  unfold delta start diff LimitRank.excess at *
  linarith only [b,c,w,y,p]

#print axioms rotate
#print axioms near
#print axioms triple
#print axioms deficit

end YMCS.Five.Exterior.Slab.AlongTime
