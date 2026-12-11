open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

open import Cubical.WildCat.Functor

open import Cubical.Container.Base using (Container)
open import Cubical.Container.GpdCont
open import Cubical.Container.Constructions as CC
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path

open import Cubical.WildCat.Instances.GpdCont
open import Cubical.WildCat.Instances.GpdEndo ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero

open import Prelude.ExtraGpdLaws

open CC.Extent hiding (Ext₁)

module Cubical.WildCat.Functor.Instances.GpdContExtent where

private module ExtentComps where
  opaque
    unfolding foldEF foldET foldGC

    ⟨_⟩ : GpdCont → Container
    ⟨ F ⟩ = unfoldGC F .fst

    ⟦_⟧ : GpdCont → GpdEndo
    ⟦ F ⟧ = foldEF record where
      private module F = GpdCont F
      open F using (S; P; isGpdS; isGpdP)
      fst = record where
        F-ob (X , isGpdX) = record where
          fst = ⟦ ⟨ F ⟩ ⟧₀ X
          snd = isGpd⟦-⟧₀ F.isGpdCont isGpdX
        F-hom = ⟦ ⟨ F ⟩ ⟧₁
        F-id = refl
        F-seq f g = refl
      snd = record where
        F-IdL f = refl
        F-IdR f = refl
        F-Assoc f g h = refl

    Ext₁ : {F G : GpdCont} (α : F ⇒ G) → GpdEndoTrans ⟦ F ⟧ ⟦ G ⟧
    Ext₁ {F} {G} α = foldET pack
      where
      open _⇒_ α
      open WildNatTrans
      pack : Σ _ (IsGpdEndoTrans {F = ⟦ F ⟧} {G = ⟦ G ⟧})
      pack .fst .N-ob (X , _) = CC.Extent.Ext₁ α X
      pack .fst .N-hom f = refl
      pack .snd = record where
        N-hom-id {x} = sym (lUnit _)
        N-hom-seq f g = ∙l lUnit _ 

    private module M = CC.Morphisms

    -- Give both transformations before refl: their projections agree, but
    -- Agda cannot infer the transformations by identifying those projections.
    F-id : {F : GpdCont} → Ext₁ (M.id {unfoldGC F .fst}) ≡ idGpdEndoTrans ⟦ F ⟧
    F-id {F} = PseudonatTrans≡
      {α = Ext₁ (M.id {unfoldGC F .fst})} {β = idGpdEndoTrans ⟦ F ⟧}
      refl λ _ → refl

    F-seq : {F G H : GpdCont} (α : F ⇒ G) (β : G ⇒ H)
      → Ext₁ (α M.⋆ β) ≡ compGpdEndoTrans (Ext₁ α) (Ext₁ β)
    F-seq α β = PseudonatTrans≡
      {α = Ext₁ (α M.⋆ β)} {β = compGpdEndoTrans (Ext₁ α) (Ext₁ β)}
      refl λ _ → lUnit refl
    
opaque
  unfolding ExtentComps.⟦_⟧

  Extent : WildFunctor GpdContWildCat GpdEndoWildCat
  Extent = record where
    open ExtentComps using (F-id; F-seq)
      renaming (⟦_⟧ to F-ob; Ext₁ to F-hom)
