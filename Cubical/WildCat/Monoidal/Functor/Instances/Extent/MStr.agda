open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

open import Cubical.Data.Unit

open import Cubical.Container.GpdCont

open import Cubical.LU2C.Pseudofunctor 
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero

open import Cubical.WildCat.Functor
open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Functor.Definition.Structure
open import Cubical.WildCat.Monoidal.Functor.Base
open import Cubical.WildCat.Monoidal.Instances.GpdCont
open import Cubical.WildCat.Monoidal.Instances.GpdEndo ℓ-zero
import Cubical.LU2C.GpdEndo.Constructions ℓ-zero as EC
open import Cubical.WildCat.Functor.Instances.GpdContExtent

module Cubical.WildCat.Monoidal.Functor.Instances.Extent.MStr where

private module GpdContMC = MonoidalWildCat GpdContMonCat
private module GpdEndoMC = MonoidalWildCat GpdEndoMonCat

private module GC where
  open import Cubical.Foundations.Function
  open GpdContMC using () renaming (𝟙 to 𝕀; _⊗_ to _⨾_)
  module _⨾_ = WildFunctor _⨾_
  _⨾₀_ = curry _⨾_.F-ob

open import Cubical.WildCat.Functor.Instances.GpdEndoComp
  using (compWild)
opaque
  unfolding 
    Extent 
    EC.Id
    isMonoidalGpdCont
    compWild

  private module Extent = WildFunctor Extent
  open Extent using () renaming (F-ob to ⟦_⟧)

  open import Prelude.ExtraGpdLaws
  open import Reflection.Reassoc
  open import Cubical.LU2C.Instances.Groupoids ℓ-zero
  open NotHGpd

  mStrΣ : Σ _ (MonoidalFunctorStr 
    GpdContMC.mStr 
    GpdEndoMC.mStr) 
  mStrΣ .fst = Extent
  mStrΣ .snd = record where
    F-𝟙 = foldET {F = EC.Id} {G = ⟦ GpdContMC.𝟙 ⟧} record where
      fst = record where
        N-ob _ x = tt , λ _ → x
        N-hom f = refl
      snd = record where
        N-hom-id = sym (lUnit _)
        N-hom-seq _ _ = lUnit _
    F-⊗ = record where
      N-ob (F , G) = foldET {F = ⟦ F ⟧ EC.⨾₀ ⟦ G ⟧} {G = ⟦ F GC.⨾₀ G ⟧}
        record where
        module F = GpdCont F
        module G = GpdCont G
        module ⟦F⟧ = GpdEndo ⟦ F ⟧
        module ⟦G⟧ = GpdEndo ⟦ G ⟧
        open ⟦G⟧ using () renaming (F₁ to ⟦G⟧₁)
        -- I had written:
        --
        -- s : S′
        --        v            fst
        -- P′ s -----> ⟦F⟧ X -------> S
        -- so this is ⟦G⟧₁ fst : ⟦G⟧ (⟦F⟧ X) ---> ⟦G⟧ S
        -- (s , v » fst) 
        --
        -- God knows what this meant to me
        fst = record where
          N-ob X (s , px) = record where
            fst = ⟦G⟧₁ {x = ⟦F⟧.F₀ X .fst} {y = F.S}
              {isx = ⟦F⟧.F₀ X .snd} {isy = F.isGpdS} fst (s , px)
            snd (p , q) = px p .snd q
          N-hom f = refl
        open WildNatTrans fst using () renaming (N-ob to α₀)
        snd = record where
          N-hom-id = reassoc!
          N-hom-seq _ _ = reassoc!
      N-hom {x} {y} (α , β) = PseudonatTrans≡ 
        -- TODO: rewrite this ilusti
        {α = GpdEndoMC._⋆_
          (compWild ℓ-zero .WildFunctor.F-hom
            (Extent.F-hom {x .fst} {y .fst} α , Extent.F-hom {x .snd} {y .snd} β))
          (N-ob y)}
        {β = GpdEndoMC._⋆_ (N-ob x)
          (Extent.F-hom (GC._⨾_.F-hom {x} {y} (α , β)))}
        (funExt λ X → refl) 
        λ f → reassoc!
