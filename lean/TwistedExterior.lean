import TwistedSymbols
import ANNS.ChapterIII.MixedWedgeSymbol
import ANNS.ChapterIII.HighestDegreeSlots

/-! # The exact symbol sequence on (m,q)-forms

The line bundle of Proposition 4.1 has rank one. In a local frame its
forms have values in the exterior algebra used in ANNS III. A real
covector is recorded as its antiholomorphic Wirtinger component.
Contraction with any nonzero component yields a primitive of the correct
bidegree. No exactness or symbol-invertibility assumption is necessary.
-/

open ANNS.EllipticLocal ANNS.Hodge ANNS.CoordinatePDE
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree
open ComplexTangent FiberHodge ExteriorAlgebra
open Function
open scoped Classical

namespace KT3.FlatLocal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6400

variable {m n p r t q : ℕ} {U : Set (Chart n)} {V : Type}

/-- In real coordinates ordered by e, ∂/∂z̄ is (∂x+i∂y)/2. -/
def antiPart (e : (Fin m ⊕ Fin m) ≃ Fin n) (ξ : Chart n) : H m :=
  fun j => (1/2 : ℂ) * ((ξ (e (.inl j)) : ℂ) + Complex.I * (ξ (e (.inr j)) : ℂ))

theorem antiPart_ne (e : (Fin m ⊕ Fin m) ≃ Fin n) {ξ : Chart n} (hξ : ξ ≠ 0) :
    antiPart e ξ ≠ 0 := by
  intro h
  apply hξ
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have hz (j : Fin m) : (ξ (e (.inl j)) : ℂ) + Complex.I * (ξ (e (.inr j)) : ℂ) = 0 :=
    (mul_eq_zero.mp (congrFun h j)).resolve_left (by norm_num)
  cases j with
  | inl j => simpa using congrArg Complex.re (hz j)
  | inr j => simpa using congrArg Complex.im (hz j)

theorem anti_symbol (a : H m) (u : Alg m) :
    symbolPlus .anti a u = gen .anti a * u := by
  rw [symbolPlus_apply,gen_sum,Finset.sum_mul]
  simp only [smul_mul_assoc]

theorem anti_square (a : H m) (u : Alg m) :
    symbolPlus .anti a (symbolPlus .anti a u) = 0 := by
  rw [anti_symbol,anti_symbol,← mul_assoc,
    show gen .anti a * gen .anti a = 0 from ι_sq_zero _,zero_mul]

theorem anti_primitive {a : H m} (ha : a ≠ 0) {u : Alg m}
    (hu : ofType m (q+1) u) (hz : symbolPlus .anti a u = 0) :
    ∃ w : Alg m, ofType m q w ∧ symbolPlus .anti a w = u := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  refine ⟨(a j)⁻¹ • ca j u, type_smul _ (ca_type j hu), ?_⟩
  have he : a j • u = symbolPlus .anti a (ca j u) := by
    have h := insert_symbol .anti a j u
    rw [hz,map_zero,eq_comm,sub_eq_zero] at h
    exact h
  rw [map_smul, ← he, inv_smul_smul₀ hj]

/-- Read the three fibers in an exterior algebra. The middle and last
reads need only be faithful. Surjectivity onto the typed forms is needed
only for the preceding degree. -/
structure ExteriorRead (m q p r t : ℕ) where
  prev : Fiber p →ₗ[ℂ] Alg m
  mid : Fiber r →ₗ[ℂ] Alg m
  next : Fiber t →ₗ[ℂ] Alg m
  onto : ∀ u, ofType m q u → ∃ z, prev z = u
  typed : ∀ u, ofType m (q+1) (mid u)
  mid_inj : Injective mid
  next_inj : Injective next

theorem ExteriorRead.exact (R : ExteriorRead m q p r t) {a : H m} (ha : a ≠ 0)
    {P : Fiber p → Fiber r} {Q : Fiber r → Fiber t}
    (hP : ∀ v, R.mid (P v) = symbolPlus .anti a (R.prev v))
    (hQ : ∀ v, R.next (Q v) = symbolPlus .anti a (R.mid v)) :
    Function.Exact P Q := by
  intro u
  constructor
  · intro h
    have hz : symbolPlus .anti a (R.mid u) = 0 := by rw [← hQ,h,map_zero]
    obtain ⟨w,hw,he⟩ := anti_primitive ha (R.typed u) hz
    obtain ⟨v,rfl⟩ := R.onto _ hw
    exact ⟨v,R.mid_inj ((hP v).trans he)⟩
  · rintro ⟨v,rfl⟩
    apply R.next_inj
    rw [hQ,hP,anti_square,map_zero]

def Model.ofExterior (e : (Fin m ⊕ Fin m) ≃ Fin n)
    (R : ExteriorRead m q p r t) (G : Weight U p) (J : Weight U r) (K : Weight U t)
    (d : Pencil V U p r) (δ : Pencil V U r t)
    (hd : ∀ y ∈ U, ∀ ξ v,
      R.mid (d.base.principal y ξ v) = symbolPlus .anti (antiPart e ξ) (R.prev v))
    (hδ : ∀ y ∈ U, ∀ ξ v,
      R.next (δ.base.principal y ξ v) = symbolPlus .anti (antiPart e ξ) (R.mid v)) :
    Model V U p r t where
  prev := G
  mid := J
  next := K
  d := d
  δ := δ
  exact y hy ξ hξ := R.exact (antiPart_ne e hξ) (hd y hy ξ) (hδ y hy ξ)

end
end KT3.FlatLocal
#print axioms KT3.FlatLocal.antiPart_ne
#print axioms KT3.FlatLocal.anti_primitive
#print axioms KT3.FlatLocal.ExteriorRead.exact
#print axioms KT3.FlatLocal.Model.ofExterior
