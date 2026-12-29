import TimeCut

/-!
# Two cuts for a full equal-time slice on a circle
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ} {o : Fin m}

def Packet (P : Plan m) (S : Fin m → Bool) (T u : ℝ) :=
  ∀ j, S j = true ↔ ∃ n : ℤ, (P.pos j 2 - u)/T = (n:ℝ)

lemma before_after (p : Packet P S T u) (a : 0 < T) :
    ∃ b₀, ∀ j, (u-T < (wind P b₀ T).pos j 2 ∧ (wind P b₀ T).pos j 2 ≤ u) ∧
      (u-T ≤ (group (wind P b₀ T) S (-T)).pos j 2 ∧
        (group (wind P b₀ T) S (-T)).pos j 2 < u) := by
  have e (j : Fin m) : ∃ b : ℤ,
      (u-T < P.pos j 2 + (b:ℝ)*T ∧ P.pos j 2 + (b:ℝ)*T ≤ u) ∧
      (u-T ≤ P.pos j 2 + (b:ℝ)*T + (if S j then -T else 0) ∧
        P.pos j 2 + (b:ℝ)*T + (if S j then -T else 0) < u) := by
    by_cases h : S j = true
    · obtain ⟨n,y⟩ := (p j).mp h
      have w := (div_eq_iff a.ne').mp y
      refine ⟨-n,?_⟩
      simp only [Int.cast_neg,neg_mul,h,if_true]
      constructor <;> constructor <;> linarith
    let v := (P.pos j 2 - u)/T
    have k : (⌊v⌋:ℝ) < v := lt_of_le_of_ne (Int.floor_le v)
      (fun r => h ((p j).mpr ⟨⌊v⌋,r.symm⟩))
    have z := (lt_div_iff₀ a).mp k
    have w := (div_lt_iff₀ a).mp (Int.lt_floor_add_one v)
    refine ⟨-⌊v⌋-1,?_⟩
    simp only [Int.cast_sub,Int.cast_neg,Int.cast_one,if_neg h,add_zero]
    constructor <;> constructor <;> linarith
  choose b y using e
  exact ⟨b,fun j => by simpa [group,wind] using y j⟩

lemma half_open (c : Clear P (cell T X Y))
    (h : ∀ j, u-T < P.pos j 2 ∧ P.pos j 2 ≤ u) : Admissible X Y T P := by
  have e : ∀ᶠ b in 𝓝[<] (T-u), ∀ j, 0 < P.pos j 2 + b ∧ P.pos j 2 + b < T := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show -P.pos j 2 < T-u by linarith [(h j).1])),self_mem_nhdsWithin]
      with b y z
    change -P.pos j 2 < b at y
    change b < T-u at z
    constructor <;> linarith [(h j).2]
  obtain ⟨b,y⟩ := e.exists
  exact ⟨c,fun _ => b,y⟩

lemma half_closed (c : Clear P (cell T X Y))
    (h : ∀ j, u-T ≤ P.pos j 2 ∧ P.pos j 2 < u) : Admissible X Y T P := by
  have e : ∀ᶠ b in 𝓝[>] (T-u), ∀ j, 0 < P.pos j 2 + b ∧ P.pos j 2 + b < T := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show T-u < T-P.pos j 2 by linarith [(h j).2])),self_mem_nhdsWithin]
      with b y z
    change b < T-P.pos j 2 at y
    change T-u < b at z
    constructor <;> linarith [(h j).1]
  obtain ⟨b,y⟩ := e.exists
  exact ⟨c,fun _ => b,y⟩

#print axioms before_after
#print axioms half_open
#print axioms half_closed

end YMCS.Marked.InfiniteBox.Cylinder.Motion
