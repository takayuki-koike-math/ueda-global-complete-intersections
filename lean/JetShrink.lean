import JetShrinkCech

/-! # A scalar finite system whose coefficients extend past the closures -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
attribute [local instance] OrderedCech.has_ext
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {V : J → Opens Y} (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    {j k : J} {p : Y} {N : Edges U Torus}
open ANNS.ChapterIII.FiberExpansion

open DivisorSystem

/-- Restriction in the base preserves the common transverse radius. -/
theorem shrink_products {r : ℝ} (h : P.HasProducts r) :
    (P.shrinkBase small).HasProducts r := by
  intro j
  change scalarBlocks n '' (P.c j '' (P.innerPatch V j : Set X)) =
    (P.d j '' (V j : Set Y)) ×ˢ Metric.ball (0 : ℂ) r
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have ht : scalarBlocks n (P.c j x) ∈ scalarBlocks n '' (P.c j '' (P.W j : Set X)) :=
      ⟨_,⟨x,hx.1,rfl⟩,rfl⟩
    rw [h j] at ht
    exact ⟨⟨P.projectBase j x,hx.2,(P.project hx.1).2⟩,ht.2⟩
  · intro hz
    have hz' : z ∈ scalarBlocks n '' (P.c j '' (P.W j : Set X)) := by
      rw [h j]
      exact ⟨Set.image_mono (base_sub small j) hz.1,hz.2⟩
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz'
    obtain ⟨p,hp,he⟩ := hz.1
    refine ⟨_,⟨x,⟨hx,?_⟩,rfl⟩,rfl⟩
    have e : P.projectBase j x = p := (P.d j).injOn (P.sub j (P.project hx).1)
      (P.sub j (base_sub small j hp)) ((P.project hx).2.trans he.symm)
    exact e.symm ▸ hp

variable (f : Site U → ℕ → ℂ)

def shrinkFamily (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    (f : Site U → ℕ → ℂ) : Site V → ℕ → ℂ :=
  fun s => f ⟨s.1,s.2.val,base_sub small s.1 s.2.property⟩

theorem shrink_read (l : ℕ) (hp : p ∈ V j) :
    readBase (fun s => shrinkFamily small f s l) j p = readBase (fun s => f s l) j p := by
  rw [readBase,dite_eq_left hp,readBase,dite_eq_left (show p ∈ U j from base_sub small j hp)]
  rfl

theorem shrink_inverse {m : ℕ} {u : X → ℂ} (hp : p ∈ V j) (h : P.InverseAt f m j p u) :
    (P.shrinkBase small).InverseAt (shrinkFamily small f) m j p u := by
  refine ⟨h.1,h.2.1,?_⟩
  let Q := P.shrinkBase small
  have hx := (Q.trace j p).mpr hp
  filter_upwards [h.2.2,P.shrink_w small hx,(Q.W j).isOpen.eventually_mem hx] with x he hw hv
  refine hw.trans (he.trans (congrArg (u x + ·) ?_))
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (· * u x ^ (l+1)) (shrink_read small f l (j := j)
    (p := P.projectBase j x) hv.2).symm

theorem shrink_finite (h : P.FiniteSystem f N) :
    (P.shrinkBase small).FiniteSystem (shrinkFamily small f) (shrinkEdges small N) := by
  constructor
  · intro l hl j p hp
    apply (h.hol l hl j p (base_sub small j hp)).congr
    exact ((V j).isOpen.eventually_mem hp).mono fun y hy => (shrink_read small f l hy).symm
  · intro m hm
    obtain ⟨u,hu,ho⟩ := h.stage m hm
    refine ⟨u,fun j p hp => P.shrink_inverse small f hp (hu j p (base_sub small j hp)),?_⟩
    intro j k p hj hk
    rw [shrink_transition small N hj hk]
    refine (ho j k p (base_sub small j hj) (base_sub small k hk)).congr' EventuallyEq.rfl ?_
    have hw := P.shrink_w small (((P.shrinkBase small).trace j p).mpr hj)
    exact hw.symm.mono fun _ hx => congrArg (· ^ (m+2)) hx

/-- The same larger open sets serve all orders. The coefficient functions
agree on the smaller sets, where they are defined intrinsically. -/
def ExtendsCoefficients (A : Atlas Y) (g : Site V → ℕ → ℂ) : Prop :=
  ∃ (D : J → Opens Y) (F : ℕ → J → Y → ℂ),
    (∀ j, closure (V j : Set Y) ⊆ (D j : Set Y)) ∧
    (∀ l, 0 < l → Hol A D (F l)) ∧
    ∀ l, 0 < l → ∀ j p, p ∈ V j → F l j p = readBase (fun s => g s l) j p

theorem shrink_extends (h : P.FiniteSystem f N) :
    ExtendsCoefficients A (shrinkFamily small f) := by
  exact ⟨U,fun l => readBase (fun s => f s l),small,h.hol,
    fun l _ _ _ hp => (shrink_read small f l hp).symm⟩

theorem shrink_system (hn : P.Normalized N) (h : P.FiniteSystem f N)
    {cov : iSup U = ⊤} {cl : Cech.Closed N} (nt : NoTorsion cov N cl)
    (cov' : iSup V = ⊤) :
    (P.shrinkBase small).Normalized (shrinkEdges small N) ∧
    NoTorsion cov' (shrinkEdges small N) (shrink_closed small cl) ∧
    (P.shrinkBase small).FiniteSystem (shrinkFamily small f) (shrinkEdges small N) ∧
    ExtendsCoefficients A (shrinkFamily small f) :=
  ⟨P.shrink_normalized small hn,(shrink_nontorsion small cov cov' cl).mpr nt,
    P.shrink_finite small f h,P.shrink_extends small f h⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_products
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_read
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_inverse
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_finite
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_extends
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_system
