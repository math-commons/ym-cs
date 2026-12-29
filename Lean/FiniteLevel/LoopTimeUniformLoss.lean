import LoopTimeUnitLoss
/-!
# A uniform finite criterion for absence of contact in every reconstruction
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

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

variable {D : RowsAt ℕ}

lemma Consistent.loss {φ : ℕ → ℕ} (r : G.Consistent l D) (e : StrictMono φ)
    (a : (G.along φ).HasLimit atTop l S) (v : TestWord) (n : ℕ) :
    Tendsto (G.lossAt D v n ∘ φ) atTop (𝓝 (Time.loss S v n)) :=
  (r e a).loss v n

def UniformLoss (G : Grid ℕ) (D : RowsAt ℕ) : Prop :=
  ∀ (v : TestWord) (ε : ℝ), 0 < ε → ∃ n, ∀ᶠ j in atTop, G.lossAt D v n j ≤ ε

lemma UniformLoss.no_jump (h : G.UniformLoss D) (r : G.Consistent l D) :
    G.Every l NoJump := by
  intro φ b S g
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  refine (A.loss_finite (r b g)).mpr fun v ε p => ?_
  obtain ⟨n,k⟩ := h v ε p
  exact ⟨n,(b.tendsto_atTop.eventually k).frequently⟩

lemma loss_failure (d : G.Grows atTop) (r : G.Consistent l D) (v : TestWord)
    {ε : ℝ} (p : 0 < ε) (n : ℕ)
    (e : ∃ᶠ j in atTop, ε < G.lossAt D v n j) :
    ∃ᶠ j in atTop, ∀ m ∈ range (n+1), ε/2 < G.lossAt D v m j := by
  obtain ⟨φ,S,b,g,k⟩ := extracted d l e
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  have a := ge_of_tendsto (Consistent.loss r b g v n) (Eventually.of_forall fun t => (k t).le)
  refine b.tendsto_atTop.frequently (Eventually.frequently ((eventually_all_finset _).mpr ?_))
  intro m h
  have t := A.loss_decreasing v (Nat.le_of_lt_succ (mem_range.mp h))
  exact (Consistent.loss r b g v m).eventually_const_lt ((half_lt_self p).trans_le (a.trans t))

theorem every_no_jump (d : G.Grows atTop) (r : G.Consistent l D) :
    G.Every l NoJump ↔ G.UniformLoss D := by
  refine ⟨fun h => ?_,fun q => q.no_jump r⟩
  by_contra! q
  unfold UniformLoss at q
  push Not at q
  obtain ⟨v,ε,p,k⟩ := q
  obtain ⟨φ,z,S,_,b,y,g,e⟩ := choose_rows d l (fun n => loss_failure d r v p n (k n))
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  obtain ⟨n,a⟩ := A.loss_iff.mp (h φ b.1 S g) v (ε/2) (by positivity)
  apply a.not_ge
  refine ge_of_tendsto (Consistent.loss r b.1 g v n) ?_
  filter_upwards [y.tendsto_atTop.eventually (eventually_ge_atTop n)] with t u
  exact (e t n (mem_range.mpr (Nat.lt_succ_of_le u))).le

end Grid

#print axioms Grid.Consistent.loss
#print axioms Grid.UniformLoss.no_jump
#print axioms Grid.loss_failure
#print axioms Grid.every_no_jump

end YMCS.Torus.WilsonLoop.Time
