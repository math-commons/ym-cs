import RepeatSheet
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

/-- A genuine double in direction zero, including rectangular spectators. -/
def Double (M N : Shape) :=
  ∀ i, (N i).val = if i = 0 then 2*(M i).val else (M i).val

lemma Double.divides (b : Double M N) (i : Axis) : (M i).val ∣ (N i).val := by
  rw [b i]
  split <;> simp

def Double.project (b : Double M N) (y : Site N) : Site M :=
  fun i => ZMod.castHom (b.divides i) _ (y i)

lemma Double.moves (b : Double M N) (y : Site N) (z : Offset) :
    b.project (atOffset y z) = atOffset (b.project y) z := by
  funext i
  simp only [Double.project,atOffset,map_add,map_intCast]

def placeSheet (N : Shape) (x : Site M) (q : Bool) : Site N :=
  fun i => ↑((x i).val + if i = 0 ∧ q = true then (M i).val else 0)

lemma sheet_val (b : Double M N) (x : Site M) (q : Bool) (i : Axis) :
    (placeSheet N x q i).val =
    (x i).val + if i = 0 ∧ q = true then (M i).val else 0 := by
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt (x i)
  rw [b i]
  by_cases t : i = 0
  · subst i; simp only [ite_true,true_and]; split <;> omega
  · rw [if_neg t,if_neg (fun h => t h.1),add_zero]
    exact this

lemma Double.back (b : Double M N) (x : Site M) (q : Bool) :
    b.project (placeSheet N x q) = x := by
  funext i
  rw [Double.project,placeSheet,map_natCast,Nat.cast_add,ZMod.natCast_zmod_val]
  split <;> simp

lemma Double.equiv (b : Double M N) :
    ∃ p : Site N ≃ Site M × Bool, ∀ y, (p y).1 = b.project y := by
  let f : Site M × Bool → Site N := fun a => placeSheet N a.1 a.2
  have a : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · rintro ⟨x,u⟩ ⟨y,v⟩ e
      change placeSheet N x u = placeSheet N y v at e
      have t := congrArg b.project e
      rw [b.back,b.back] at t
      subst y
      have j := congrArg ZMod.val (congrFun e 0)
      rw [sheet_val b,sheet_val b] at j
      cases u <;> cases v <;> simp at j ⊢
    · have c (G : Shape) : Fintype.card (Site G) = ∏ i, (G i).val := by simp [Site]
      rw [Fintype.card_prod,Fintype.card_bool,c,c]
      simp [Axis,Fin.prod_univ_three,b 0,b 1,b 2]
      ring
  let p := Equiv.ofBijective f a
  refine ⟨p.symm,?_⟩
  intro y
  obtain ⟨⟨x,u⟩,rfl⟩ := p.surjective y
  rw [p.symm_apply_apply]
  exact (b.back x u).symm

end Repeated

end
end YMCS.Torus.Vacuum.Forest
