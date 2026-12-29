-- BEGIN VIBE
open import Cubical.LU2C.Pseudofunctor using (module Pseudofunctor)
open import Cubical.WildCat.FullSub using (⟨_⟩)
-- END VIBE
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

open import Cubical.WildCat.AsLU2C.Instances
open NotWC GpdContWildCat
open NotWC GpdEndoWildCat

open import Prelude.ExtraGpdLaws

open CC.Extent hiding (Ext₁)

module Cubical.WildCat.Functor.Instances.GpdContExtent where

opaque
  unfolding Pseudofunctor.str GpdCont.isGpdCont
    
  ⟦_⟧ : GpdCont → GpdEndo
  ⟦ F ⟧ = record where
    private module F = GpdCont F
    fst = record where
      F-ob X = record where
        fst = ⟦ F.str ⟧₀ ⟨ X ⟩
        snd = isGpd⟦-⟧₀ F.isGpdCont (X .snd)
      F-hom = ⟦ F.str ⟧₁
      F-id = refl
      F-seq f g = refl
    snd = GpdEndoConv.fromStrict record where
      F-IdL f = refl
      F-IdR f = refl
      F-Assoc f g h = refl

  Ext₁ : {F G : GpdCont} (α : F ⇒ G) → GpdEndoTrans ⟦ F ⟧ ⟦ G ⟧
  Ext₁ {F} {G} α = record where
    open _⇒_ α
    fst = record where
      N-ob X = CC.Extent.Ext₁ α ⟨ X ⟩
      N-hom f = refl
    snd = GpdEndoTransConv.fromStrict 
      {F = ⟦ F ⟧} {⟦ G ⟧}
      record where
      N-hom-id {x} = sym (lUnit _)
      N-hom-seq f g = ∙l lUnit _

  private module M = CC.Morphisms

  F-id : {F : GpdCont} → Ext₁ (id {x = F}) ≡ id {x = ⟦ F ⟧}
  F-id = PseudonatTrans≡ refl λ _ → refl

  F-seq : {F G H : GpdCont} (α : F ⇒ G) (β : G ⇒ H)
    → Ext₁ (α ⋆ β) ≡ Ext₁ α ⋆ Ext₁ β
  F-seq α β = PseudonatTrans≡ refl λ _ → lUnit refl

  Extent : WildFunctor GpdContWildCat GpdEndoWildCat
  Extent = record where
    F-ob = ⟦_⟧
    F-hom = Ext₁
    F-id = F-id
    F-seq = F-seq

