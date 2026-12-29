import BoxWordCompare

/-!
# A common exponential rate on comparable integer boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}

def Window (l : ℕ) (P : Plan m) (n : ℕ) (H : ℝ) :=
  ∀ a b c, band n a → band n b → band n c →
    dist (view l P a b c) (view l P n n n) ≤ H

lemma triangle (l : ℕ) (h : Valid P) (q : Room P n) {X Y Z : ℝ}
    (x : Edges l (spin P) n X) (y : Edges l (spin (spin P)) n Y)
    (z : Edges l P n Z) : Window l P n (X+Y+Z) := by
  intro a b c A B D
  have g : band n n := ⟨le_rfl,by omega⟩
  have p := q.mono A.1
  have t := q.mono B.1
  have u := x n n n a g g g A A.1
  rw [view_cycle l h p q q,view_cycle l h q q q] at u
  have v := y n a n b g A g B B.1
  rw [view_cycle l h.spin_valid t.spin_room q.spin_room p.spin_room,
    view_cycle l h.spin_valid q.spin_room q.spin_room p.spin_room,
    view_cycle l h p t q, view_cycle l h p q q] at v
  have j := z a b n c A B g D D.1
  exact (dist_triangle _ (view l P a b n) _).trans
    ((add_le_add j ((dist_triangle _ (view l P a n n) _).trans
      (add_le_add v u))).trans_eq (by ring))

theorem windows (t : Rates l μ) (h : Valid P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Window l P n (C * exp (-μ)^n) := by
  obtain ⟨X,a,x⟩ := t _ h.spin_valid
  obtain ⟨Y,b,y⟩ := t _ h.spin_valid.spin_valid
  obtain ⟨Z,c,z⟩ := t _ h
  refine ⟨X+Y+Z,by positivity,?_⟩
  filter_upwards [h.rooms,x,y,z] with n u p q r
  rw [add_mul,add_mul]
  exact triangle l h u p q r

lemma geometric {f : ℕ → ℂ} {x : ℝ} (q : x < 1)
    (u : ∀ᶠ n in atTop, dist (f n) (f (n+1)) ≤ C*x^n) :
    ∃ z : ℂ, Tendsto f atTop (𝓝 z) ∧ ∀ᶠ n in atTop, dist (f n) z ≤ C*x^n/(1-x) := by
  obtain ⟨j,h⟩ := eventually_atTop.1 u
  have a (n) : dist (f (n+j)) (f (n+1+j)) ≤ C*x^j*x^n := by
    rw [show n+1+j=n+j+1 by omega, mul_assoc,← pow_add,add_comm j n]
    exact h _ (by omega)
  obtain ⟨z,e⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n => f (n+j)) x (C*x^j) q a)
  have b := (tendsto_add_atTop_iff_nat j).mp e
  refine ⟨z,b,eventually_atTop.2 ⟨j,fun n r => ?_⟩⟩
  have w := dist_le_of_le_geometric_of_tendsto x (C*x^j) q a e (n-j)
  change dist (f (n-j+j)) z ≤ _ at w
  rw [Nat.sub_add_cancel r,mul_assoc,← pow_add,Nat.add_sub_of_le r] at w
  exact w


def plane (l : ℕ) (P : Plan m) := limUnder atTop (fun n => view l P n n n)

def Converges (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Valid P →
    Tendsto (fun n => view l P n n n) atTop (𝓝 (plane l P)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a b c, band n a → band n b → band n c →
      dist (view l P a b c) (plane l P) ≤ C*exp (-μ)^n

theorem convergence (q : 0 < μ) (t : Rates l μ) : Converges l μ := by
  intro m P h
  obtain ⟨C,p,f⟩ := windows t h
  have x : exp (-μ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have u : ∀ᶠ n in atTop, dist (view l P n n n) (view l P (n+1) (n+1) (n+1)) ≤
      C*exp (-μ)^n := by
    filter_upwards [f,eventually_gt_atTop 0] with n w r
    have a : band n (n+1) := ⟨by omega,by omega⟩
    rw [dist_comm]
    exact w _ _ _ a a a
  obtain ⟨z,e,v⟩ := geometric (f:=fun n => view l P n n n) x u
  have b : plane l P = z := e.limUnder_eq
  rw [b]
  have y : 0 < 1-exp (-μ) := sub_pos.mpr x
  refine ⟨e,C+C/(1-exp (-μ)),by positivity,?_⟩
  filter_upwards [f,v] with n d j
  intro a b c A B D
  rw [add_mul,div_mul_eq_mul_div]
  exact (dist_triangle _ (view l P n n n) _).trans (add_le_add (d _ _ _ A B D) j)

theorem infinite_words (s : Scalar l r) : ∃ μ, 0 < μ ∧ Converges l μ := by
  obtain ⟨μ,p,h⟩ := rates s
  exact ⟨μ,p,convergence p h⟩

#print axioms triangle
#print axioms windows
#print axioms geometric
#print axioms convergence
#print axioms infinite_words

end YMCS.Marked.InfiniteBox
