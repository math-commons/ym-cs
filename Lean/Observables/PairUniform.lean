import PairCover

/-!
# One fixed starting torus controls all larger scheduled cubes uniformly
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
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
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

def Carries (l : ℕ) (c : Span) (K : ℝ) (n : ℕ) :=
  ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Free.Fits P c → 0 ≤ H →
    FreeFull l P c c c H → Room P n ∧ Full l P n n n (K*H)

theorem carries (s : Scalar l r) (c : Span) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, Carries l c K n := by
  obtain ⟨E,_,e⟩ := Strong.stable s
  obtain ⟨J,p,z⟩ := affordable s
  obtain ⟨u,y⟩ := eventually_atTop.mp z
  have v : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  obtain ⟨n,b,q,i⟩ := (e.and ((v.eventually (eventual_schedule c)).and
    (eventually_ge_atTop u))).exists
  have o : 0 < 2*n := by have := b.pos;omega
  obtain ⟨_,_,_,_,f,_⟩ := s
  obtain ⟨M,t,x⟩ := Free.extension (d:=Free.regular o) f q
  have j : 0 < J := zero_lt_one.trans_le p
  refine ⟨J^3*(Real.exp (6*E n)*M),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*n)] with d₀ h
  intro m P H g a r
  obtain ⟨k,w,l₀⟩ := reach b.pos h
  have r₀ := g.scheduled o q.le
  have c₁ := b.bound r₀ (mul_nonneg t.le a) (x g r) k
  have v₀ : 2*n ≤ 2*(2^k*n) :=
    Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by positivity))
  have u₀ : Widens l (2*(2^k*n)) J := y _ (by omega)
  rw [mul_assoc,mul_assoc]
  exact ⟨r₀.mono (by omega),u₀.cube p w l₀ (r₀.mono v₀) c₁⟩

#print axioms carries

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
