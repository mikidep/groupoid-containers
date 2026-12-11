open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit
  (ℓ : Level) where

open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ using (compWild)

open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ
-- END VIBE

open import Cubical.WildCat.AsLU2C.Instances
open import Reflection.Reassoc
open import Prelude.ExtraGpdLaws

-- BEGIN VIBE
module _ (F : GpdEndo) where
  opaque
    unfolding _⨾₀_ foldET Id
    -- TODO: check vibe
    ⊗rUnit-ob : GpdEndoTrans (F ⨾₀ Id) F
    ⊗rUnit-ob = foldET parts
      where
      -- TODO: check vibe
      parts : GpdEndoTransΣ (F ⨾₀ Id) F
      parts = record where
        fst = record where
          N-ob _ = idfun _
          N-hom _ = refl
        snd = record where
          N-hom-id {x} = reassoc!
          N-hom-seq f g = reassoc!

private ρ₀ = ⊗rUnit-ob

module _ {F G : GpdEndo} (α : GpdEndoTrans F G) where
  open GpdEndoTrans α using () renaming (N-ob to α₀; N-hom to α□)

  open NotHGpd
  open NotWC GpdEndoWildCat

  opaque
    unfolding _⨾₁_ ⊗rUnit-ob foldET Id
    -- TODO: check vibe
    ⊗rUnit-hom : (α ⨾₁ id) ⋆ ρ₀ G ≡ ρ₀ F ⋆ α
    ⊗rUnit-hom = PseudonatTrans≡
      (funExt λ x → refl {x = α₀ x}) λ f → aux f
      where
      -- TODO: check vibe
      aux : ∀ {x y} (f : HGpd[ x , y ])
        → (((refl ∙ α□ {x} {y} f ∙ refl) ∙ refl) ∙ refl) ≡ refl ∙ α□ f
      aux f = reassoc!

module _ (F : GpdEndo) where
  opaque
    unfolding ⊗rUnit-ob foldET
    -- TODO: check vibe
    ⊗rUnit-inv : GpdEndoTrans F (F ⨾₀ Id)
    ⊗rUnit-inv = foldET parts
      where
      -- TODO: check vibe
      parts : GpdEndoTransΣ F (F ⨾₀ Id)
      parts = record where
        fst = record where
          N-ob _ = idfun _
          N-hom _ = refl
        snd = record where
          N-hom-id {x} = reassoc!
          N-hom-seq f g = reassoc!

    -- TODO: check vibe
    ⊗rUnit-isIs : wildIsIso {C = GpdEndoWildCat} {x = F ⨾₀ Id} {F} (ρ₀ F)
    ⊗rUnit-isIs = record where
      inv' = ⊗rUnit-inv
      sect = PseudonatTrans≡
        {α = compGpdEndoTrans ⊗rUnit-inv (ρ₀ F)}
        {β = idGpdEndoTrans F}
        refl λ _ → sym (lUnit refl)
      retr = PseudonatTrans≡
        {α = compGpdEndoTrans (ρ₀ F) ⊗rUnit-inv}
        {β = idGpdEndoTrans (F ⨾₀ Id)}
        refl λ _ → sym (lUnit refl)
-- END VIBE

-- BEGIN VIBE
opaque
  unfolding compWild
  -- TODO: check vibe
  ⊗rUnit : WildNatIso GpdEndoWildCat GpdEndoWildCat
    (restrFunctorᵣ compWild Id)
    (idWildFunctor GpdEndoWildCat)
  ⊗rUnit = record where
    trans = record where
      N-ob = ρ₀
      N-hom = ⊗rUnit-hom
    isIs = ⊗rUnit-isIs
-- END VIBE
