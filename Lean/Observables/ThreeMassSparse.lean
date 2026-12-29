import ThreeMassResponse

/-!
# Two readings suffice at arbitrarily late pairs of times for each rational word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

lemma Curve.late (q : Curve f) (p : 0 < C)
    (w : ∃ᶠ n : ℕ in atTop, f n ≤ exp (-(n:ℝ)*μ)^2*C) : μ ≤ effective f 0 := by
  by_contra! r
  have a : 0 < 2*(μ-effective f 0) := by linarith
  obtain ⟨k,h,i⟩ := (w.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((log C-log (f 0))/(2*(μ-effective f 0)))))).exists
  change (log C-log (f 0))/(2*(μ-effective f 0)) < (k:ℝ) at i
  rw [div_lt_iff₀ a] at i
  have e := log_le_log (q.pos k) h
  rw [log_mul (by positivity) p.ne',log_pow,log_exp] at e
  have t := q.lower 0 k
  rw [zero_add] at t
  push_cast at e
  linarith only [i,t,e]

def Sparse (l : ℕ) (μ : ℝ) :=
  ∀ w : Trial, ∃ C : ℝ, 0 < C ∧
    ∃ᶠ n : ℕ in atTop, slope l (word w) n ≤ exp (-(n:ℝ)*μ)^2*C

lemma slope_bound (g : Theory l A φ) (q : Gap A μ) (x : StateWord) :
    BoundedAt (slope l x) μ := by
  rw [slope_orbit g]
  exact orbit_bound q _ _ (fun y _ => inner_zero_right _)

theorem Sparse.decay (s : Scalar l r) (a : Sparse l μ) : Decay l μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [step_iff s]
  intro x
  by_contra! h
  obtain ⟨w,v⟩ := rational_witness (w₀:=x) (μ:=μ) s (sub_pos.mpr h)
  obtain ⟨p,e⟩ := (witness s _).mp v
  obtain ⟨C,b,d⟩ := a w
  exact e.not_ge ((word_curve g p).late b (d.mono fun j u => (curv_le_slope g _ j).trans u))

theorem sparse_iff (s : Scalar l r) (v : 0 < μ) : Sparse l μ ↔ Decay l μ := by
  refine ⟨Sparse.decay s,fun y x => ?_⟩
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  obtain ⟨C,p⟩ := slope_bound g ((g.gap _ v).mpr y) (word x)
  exact ⟨max C 1,one_pos.trans_le (le_max_right _ _),Frequently.of_forall fun j =>
    (p j).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))⟩

#print axioms Curve.late
#print axioms slope_bound
#print axioms Sparse.decay
#print axioms sparse_iff

end YMCS.Marked.InfiniteBox.Mass
