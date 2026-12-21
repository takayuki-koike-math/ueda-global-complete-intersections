import JetOrder
import ANNS.ChapterIII.AtlasSheaf
import ANNS.ChapterIII.StalkCoherenceCriterion

/-! # Holomorphic divisibility as a power of a principal stalk ideal -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open QuotientCoherence (germAt germAt_res)
open scoped Classical Topology

namespace KT3.Jet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {T V W : Opens X} {x : X}

theorem germ_equal (ht : x ∈ T) (hv : x ∈ V) (s : A.Ring T) (t : A.Ring V) :
    germAt A.object ht s = germAt A.object hv t ↔
      Atlas.extend s =ᶠ[𝓝 x] Atlas.extend t := by
  constructor
  · intro he
    obtain ⟨D,hd,a,b,h⟩ := A.object.space.presheaf.germ_eq x ht hv s t he
    filter_upwards [D.isOpen.eventually_mem hd] with y hy
    exact (Atlas.extend_eq s ⟨y,a.le hy⟩).trans
      ((congrArg (fun f : A.Ring D => f.val ⟨y,hy⟩) h).trans
        (Atlas.extend_eq t ⟨y,b.le hy⟩).symm)
  · intro he
    obtain ⟨D,hs,ho,hd⟩ := mem_nhds_iff.mp
      (he.and ((T ⊓ V).isOpen.eventually_mem (show x ∈ T ⊓ V from ⟨ht,hv⟩)))
    let B : Opens X := ⟨D,ho⟩
    have a : B ≤ T := fun _ hy => (hs hy).2.1
    have b : B ≤ V := fun _ hy => (hs hy).2.2
    have h : A.object.space.presheaf.map (homOfLE a).op s =
        A.object.space.presheaf.map (homOfLE b).op t := by
      apply Subtype.ext
      funext y
      exact (Atlas.extend_eq s ⟨y.val,a y.property⟩).symm.trans
        (((hs y.property).1).trans (Atlas.extend_eq t ⟨y.val,b y.property⟩))
    exact (germAt_res (R := A.object) a hd s).symm.trans
      ((congrArg (germAt A.object (U := B) hd) h).trans (germAt_res (R := A.object) b hd t))

theorem germ_product (ht : x ∈ T) (hv : x ∈ V) (hw : x ∈ W)
    (s : A.Ring T) (b : A.Ring V) (w : A.Ring W) (d : ℕ) :
    germAt A.object ht s = germAt A.object hw w ^ d * germAt A.object hv b ↔
      ∀ᶠ y in 𝓝 x, Atlas.extend s y = Atlas.extend w y ^ d * Atlas.extend b y := by
  have hx : x ∈ W ⊓ V := ⟨hw,hv⟩
  let a : A.Ring (W ⊓ V) := A.object.space.presheaf.map
    (homOfLE (inf_le_left : W ⊓ V ≤ W)).op w
  let c : A.Ring (W ⊓ V) := A.object.space.presheaf.map
    (homOfLE (inf_le_right : W ⊓ V ≤ V)).op b
  have hg : germAt A.object hx (a ^ d * c) = germAt A.object hw w ^ d * germAt A.object hv b := by
    unfold a c
    rw [map_mul,map_pow,germAt_res,germAt_res]
  have he : Atlas.extend (A := A) (W := W ⊓ V) (a ^ d * c) =ᶠ[𝓝 x]
      fun y => Atlas.extend w y ^ d * Atlas.extend b y := by
    filter_upwards [(W ⊓ V).isOpen.eventually_mem hx] with y hy
    let z : ↥(W ⊓ V) := ⟨y,hy⟩
    have e : (a ^ d * c).val z = a.val z ^ d * c.val z := by
      rw [← Atlas.value,← Atlas.value,← Atlas.value,map_mul,map_pow]
    exact (Atlas.extend_eq (a ^ d * c) z).trans
      (e.trans (congrArg₂ (· * ·) (congrArg (· ^ d) (Atlas.extend_eq w ⟨y,hy.1⟩).symm)
        (Atlas.extend_eq b ⟨y,hy.2⟩).symm))
  rw [← hg,germ_equal ht hx s (a ^ d * c)]
  exact ⟨fun h => h.trans he,fun h => EventuallyEq.trans h he.symm⟩

theorem stalk_order_iff (ht : x ∈ T) (hw : x ∈ W)
    (s : A.Ring T) (w : A.Ring W) (d : ℕ) :
    germAt A.object ht s ∈ (Ideal.span {germAt A.object hw w}) ^ d ↔
      Order A x (Atlas.extend w) d (Atlas.extend s) := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨V,hv,c,rfl⟩ := A.object.space.presheaf.exists_germ_eq b
    exact ⟨Atlas.extend (A := A) c,Atlas.extend_good c hv,(germ_product ht hv hw s c w d).mp hb⟩
  · rintro ⟨b,hb,he⟩
    obtain ⟨D,h,ho,hd⟩ := mem_nhds_iff.mp hb.near
    let V : Opens X := ⟨D,ho⟩
    let c := A.ofGood V b (fun _ hy => h hy)
    refine ⟨germAt A.object (U := V) hd c,(germ_product ht hd hw s c w d).mpr ?_⟩
    filter_upwards [he,V.isOpen.eventually_mem (show x ∈ V from hd)] with y hy hy'
    exact hy.trans (congrArg (Atlas.extend w y ^ d * ·) (Atlas.extend_eq c ⟨y,hy'⟩).symm)

end
end KT3.Jet
#print axioms KT3.Jet.germ_equal
#print axioms KT3.Jet.germ_product
#print axioms KT3.Jet.stalk_order_iff
