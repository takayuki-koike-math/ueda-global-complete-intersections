import CLPTMonoFrame
import ANNS.ChapterIII.FrameSections
import CanonicalDual
import LinearRescale

/-! # Recovering holomorphic frames from actual rank-one sheaf frames

In a frame of the sheaf of sections the vector represented by the constant
one is a basis in each fiber.  Its coefficient on an overlap is the value
of the sheaf transition function.
-/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
namespace BundleFrame

section
variable {X : AlgebraicGeometry.RingedSpace.{0}} {M N : Modules.Mod X}
    {U V T : Opens X}

def move (e : M ≅ N) (r : Frame N U) : Frame M U :=
  ((PoleFrame.one r).transport e).lineFrame

theorem move_coeff (e : M ≅ N) (r : Frame N U) (s : Frame N V) (h : T ≤ U) (k : T ≤ V) :
    coeff (move e r) (move e s) h k = coeff r s h k := by
  rw [move,move,Triv.line_change,Triv.transport_change,← Triv.line_change]
  rfl

end

variable {X : TopCat.{0}} {AX : Atlas X} {U V T : Opens X} {x : X}
    (E : HolBundle.Object AX 1) (r : Frame E.sheaf U)

def atPoint (hx : x ∈ U) : E.V x :=
  E.data.predicate.ev (vec r le_rfl 1) ⟨x,hx⟩

theorem on_subopen (h : T ≤ U) (z : T) :
    E.data.predicate.ev (vec r h 1) z = atPoint E r (h z.property) := by
  have e : vec r h 1 = resM h (vec r le_rfl 1) := by
    simpa only [map_one] using vec_res r le_rfl h 1
  rw [e]
  rfl

theorem span (h : T ≤ U) (s : sec E.sheaf T) (z : T) :
    E.data.predicate.ev s z = AX.object.value z (val r h s) • atPoint E r (h z.property) := by
  have he : s = val r h s • vec r h 1 := by
    rw [← map_smul,smul_eq_mul,mul_one,vec_val]
  rw [← on_subopen E r h z,Atlas.value]
  exact congrArg (fun t => E.data.predicate.ev t z) he

theorem atPoint_ne (hx : x ∈ U) : atPoint E r hx ≠ 0 := by
  obtain ⟨j,hj⟩ := E.data.cover x
  let e := E.data.localFrame j
  let T := U ⊓ E.data.U j
  let z : T := ⟨x,hx,hj⟩
  let s := e.basisChart.basis (show T ≤ E.data.U j from inf_le_right) 0
  have hs := span E r inf_le_left s z
  rw [e.basis_apply] at hs
  intro hz
  rw [hz,smul_zero] at hs
  exact (e.basis ⟨x,hj⟩).ne_zero 0 hs

theorem line_span {b : E.V x} (hb : b ≠ 0) (z : E.V x) : ∃ c : ℂ, z = c • b := by
  obtain ⟨j,hj⟩ := E.data.cover x
  have he : E.data.read j x b 0 ≠ 0 := by
    intro h
    have h0 : E.data.read j x b = 0 := funext fun k => by
      rw [show k = 0 from Subsingleton.elim _ _]
      exact h
    apply hb
    rw [← E.data.write_read hj b,h0,map_zero]
  refine ⟨E.data.read j x z 0 / E.data.read j x b 0,?_⟩
  apply (E.data.frameEquiv j x hj).injective
  change E.data.read j x z = E.data.read j x _
  rw [map_smul]
  funext k
  rw [show k = 0 from Subsingleton.elim _ _]
  exact (div_mul_cancel₀ _ he).symm

def basis (z : U) : Module.Basis (Fin 1) ℂ (E.V z.val) :=
  Module.Basis.mk (v := fun _ => atPoint E r z.property)
    (by
      apply Fintype.linearIndependent_iff.mpr
      intro f e j
      rw [Fin.sum_univ_one] at e
      rw [show j = 0 from Subsingleton.elim _ _]
      exact (smul_eq_zero.mp e).resolve_right (atPoint_ne E r z.property))
    (by
      intro v _
      obtain ⟨c,rfl⟩ := line_span E (atPoint_ne E r z.property) v
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))

theorem basis_eq (z : U) (j : Fin 1) : basis E r z j = atPoint E r z.property := by
  rw [basis,Module.Basis.mk_apply]

def hol : E.data.Frame U where
  basis := basis E r
  sections j := by
    simp_rw [basis_eq]
    exact E.data.ev_section (vec r le_rfl 1)

theorem write (hx : x ∈ U) :
    (hol E r).write x (Pi.single 0 1) = atPoint E r hx :=
  ((hol E r).column hx 0).trans (basis_eq E r ⟨x,hx⟩ 0)

theorem change (s : Frame E.sheaf V) (hx : x ∈ U) (hy : x ∈ V) :
    (hol E r).read x ((hol E s).write x (Pi.single 0 1)) 0 = ratio r s x := by
  let z : ↥(U ⊓ V) := ⟨x,hx,hy⟩
  have hs := span E r inf_le_left (vec s inf_le_right 1) z
  rw [on_subopen] at hs
  have hc : atPoint E s hy = ratio r s x • atPoint E r hx := by
    rw [ratio_val r s z]
    exact hs
  rw [write E s hy,hc,← write E r hx,map_smul,(hol E r).read_write hx,
    Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]

end BundleFrame
end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.BundleFrame.move_coeff
#print axioms KT3.CI.CLPT.BundleFrame.on_subopen
#print axioms KT3.CI.CLPT.BundleFrame.span
#print axioms KT3.CI.CLPT.BundleFrame.atPoint_ne
#print axioms KT3.CI.CLPT.BundleFrame.line_span
#print axioms KT3.CI.CLPT.BundleFrame.basis_eq
#print axioms KT3.CI.CLPT.BundleFrame.write
#print axioms KT3.CI.CLPT.BundleFrame.change
