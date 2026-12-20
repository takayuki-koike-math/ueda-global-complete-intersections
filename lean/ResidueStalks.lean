import IdealDuality
import StructureDual
import ANNS.ChapterIII.ExactBySections
import ANNS.ChapterII.RingedAdjunction

/-! # The residue sequence, checked on germs of the canonical sheaves. -/
open CategoryTheory TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterII.SheafModules
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000

namespace KT3.ResidueStalks
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {by' : A.Pure d} {i : A.object ⟶ AX.object}

abbrev image (i : A.object ⟶ AX.object) (by' : A.Pure d) : Serre.Coefficients AX :=
  (Modules.direct i.val.toShHom).obj (canonical by')

abbrev atGerm {M N : Serre.Coefficients AX} (f : M ⟶ N) (x : X) :=
  (stalkMap (X := X) (structureSheaf AX.object) x f).hom

variable {j : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ image i by'}

/-- In the frames corresponding to a local equation w, j and p become
multiplication by w and reduction mod the ideal of Y. Off Y, w may be 1.
The quotient can then be the zero ring. -/
structure Frames (j : canonical bx ⟶ pole i bx) (p : pole i bx ⟶ image i by')
    (x : X) (w : LocalRing AX.object x) where
  regular : fiber (canonical bx) x ≃+ LocalRing AX.object x
  simple : fiber (pole i bx) x ≃+ LocalRing AX.object x
  along : fiber (image i by') x ≃+ (LocalRing AX.object x ⧸ (defining i).atPoint x)
  include_eq : ∀ a, simple (atGerm j x a) = w * regular a
  residue_eq : ∀ a, along (atGerm p x a) =
    Ideal.Quotient.mk ((defining i).atPoint x) (simple a)

def HasFrames (j : canonical bx ⟶ pole i bx) (p : pole i bx ⟶ image i by') :=
  ∀ (x : X) (w : LocalRing AX.object x), w ∈ (nonZeroDivisors (LocalRing AX.object x)) →
    (defining i).atPoint x = Ideal.span {w} → Nonempty (Frames j p x w)

theorem stalk_exact {x : X} {w : LocalRing AX.object x} (f : Frames j p x w)
    (hw : w ∈ nonZeroDivisors (LocalRing AX.object x))
    (he : (defining i).atPoint x = Ideal.span {w}) :
    Function.Injective (atGerm j x) ∧ Function.Exact (atGerm j x) (atGerm p x) ∧
    Function.Surjective (atGerm p x) := by
  refine ⟨?_,?_,?_⟩
  · intro a b h
    apply f.regular.injective
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hw).1
    rw [mul_sub,← f.include_eq,← f.include_eq,h,sub_self]
  · intro a
    rw [← f.along.map_eq_zero_iff, f.residue_eq, Ideal.Quotient.eq_zero_iff_mem,
      he, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨f.regular.symm t,f.simple.injective ?_⟩
      rw [f.include_eq,AddEquiv.apply_symm_apply,ht]
    · rintro ⟨b,rfl⟩
      exact ⟨f.regular b,f.include_eq b⟩
  · intro b
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (f.along b)
    refine ⟨f.simple.symm t,f.along.injective ?_⟩
    rw [f.residue_eq,AddEquiv.apply_symm_apply,ht]

variable [T2Space X] [SecondCountableTopology X]
    (hi : ClosedEmbedding.Presentation i) (h : HasFrames j p)

include hi h in
theorem stalks (x : X) :
    Function.Injective (atGerm j x) ∧ Function.Exact (atGerm j x) (atGerm p x) ∧
    Function.Surjective (atGerm p x) := by
  obtain ⟨U,hx,w,hg,hr,_⟩ := local_generator hi
    (fun y => (bx _).trans (congrArg Nat.succ (by' y).symm)) x
  exact stalk_exact (Classical.choice (h x _ (hr ⟨x,hx⟩) (hg ⟨x,hx⟩)))
    (hr ⟨x,hx⟩) (hg ⟨x,hx⟩)

include hi h in
theorem composite : j ≫ p = 0 := by
  ext U s
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf (structureSheaf AX.object)).obj
    (image i by')) U.unop
  intro x hx
  have hs := (stalks hi h x).2.1
  have he := (hs (atGerm j x (germ (canonical bx) hx s))).mpr ⟨_,rfl⟩
  have hj := stalkMap_germ (X := X) (structureSheaf AX.object) x j U.unop hx s
  have hp := stalkMap_germ (X := X) (structureSheaf AX.object) x p U.unop hx (j.val.app U s)
  exact hp.symm.trans ((congrArg (atGerm p x) hj.symm).trans
    (he.trans (map_zero (germ (image i by') hx)).symm))

theorem short : (ShortComplex.mk j p (composite hi h)).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · apply (exact_iff_stalkFunctor_map_exact (X := X) _).mpr
    intro x
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun a ha => ((stalks hi h x).2.1 a).mp ha
  · exact (mono_iff_injective_stalkMap (X := X) j).mpr fun x => (stalks hi h x).1
  · exact (epi_iff_surjective_stalkMap (X := X) p).mpr fun x => (stalks hi h x).2.2

end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.stalk_exact
#print axioms KT3.ResidueStalks.composite
#print axioms KT3.ResidueStalks.short
