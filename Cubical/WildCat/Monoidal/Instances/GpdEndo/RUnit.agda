open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Functor.Instances.GpdEndoComp using (compWild)

module Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit 
  (ℓ : Level) where

open import Cubical.LU2C.Pseudofunctor using (functorParts; mkPseudofunctor)
open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.Constructions ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero

open import Cubical.WildCat.AsLU2C.Instances
open import Prelude.Reassoc
open import Reflection.Reassoc
open import Prelude.ExtraGpdLaws

module _ (F : GpdEndo) where
  open WildNatTrans
  open IsGpdEndoTrans
  open GpdEndoTransConv

  private module F = GpdEndo F

  -- BEGIN VIBE
  opaque
    unfolding GpdEndo.str functorParts mkPseudofunctor _⨾₀_ mkEndoTrans transParts mkPseudonatTrans GpdEndoTrans.parts Id idPseudonatTrans compPseudonatTrans
    -- TODO: check vibe
    ⊗rUnit-ob : GpdEndoTrans (F ⨾₀ Id) (F)
    ⊗rUnit-ob = mkEndoTrans raw (fromStrict {F = F ⨾₀ Id} {F} {α = raw} strictGoal)
      where
      -- TODO: check vibe
      raw : WildNatTrans HGpdRaw HGpdRaw (GpdEndo.str (F ⨾₀ Id)) (GpdEndo.str (F))
      raw .N-ob _ = idfun _
      raw .N-hom _ = refl

      -- TODO: check vibe
      strictGoal : IsGpdEndoTrans {F = F ⨾₀ Id} {F} raw
      strictGoal .N-hom-id {x} = reassoc!
      strictGoal .N-hom-seq f g = reassoc!
  -- END VIBE

module _ {F G : GpdEndo} (α : GpdEndoTrans F G) where
  open GpdEndoTrans {F = F} {G} α using ()
    renaming (N-ob to α₀; N-hom to α□)

  private
    ρ₀ = ⊗rUnit-ob
    module F = GpdEndo F
    module G = GpdEndo G

  open NotHGpd
  open NotWC GpdEndoWildCat

  -- BEGIN VIBE
  opaque
    unfolding GpdEndo.str functorParts mkPseudofunctor _⨾₀_ mkEndoTrans transParts mkPseudonatTrans GpdEndoTrans.parts _⨾₁_ ⊗rUnit-ob Id idPseudonatTrans compPseudonatTrans
    -- TODO: check vibe
    ⊗rUnit-hom :
      _⋆_ {x = F ⨾₀ Id} {G ⨾₀ Id} {G}
        (_⨾₁_ {F = F} {G} {Id} {Id} α (idPseudonatTrans Id))
        (ρ₀ G)
      ≡ _⋆_ {x = F ⨾₀ Id} {F} {G} (ρ₀ F) α
    -- BEGIN VIBE
    -- TODO: check vibe
    ⊗rUnit-hom = GpdEndoTrans≡ {F = F ⨾₀ Id} {G}
      {α = compPseudonatTrans {F = F ⨾₀ Id} {G ⨾₀ Id} {G}
        (_⨾₁_ {F = F} {G} {Id} {Id} α (idPseudonatTrans Id)) (ρ₀ G)}
      {β = compPseudonatTrans {F = F ⨾₀ Id} {F} {G} (ρ₀ F) α}
      refl λ {x} {y} f → naturality {x} {y} f
      where
      -- TODO: check vibe
      naturality : ∀ {x y} (f : HGpdRaw [ x , y ])
        → (((refl ∙ α□ {x} {y} f ∙ refl) ∙ refl) ∙ refl) ≡ refl ∙ α□ {x} {y} f
      naturality f = reassoc!
    -- END VIBE
  -- END VIBE

module _ (F : GpdEndo) where
  open WildNatTrans
  open IsGpdEndoTrans
  open GpdEndoTransConv
  open wildIsIso

  private module F = GpdEndo F

  -- BEGIN VIBE
  opaque
    unfolding GpdEndo.str functorParts mkPseudofunctor _⨾₀_ mkEndoTrans transParts mkPseudonatTrans GpdEndoTrans.parts ⊗rUnit-ob Id idPseudonatTrans compPseudonatTrans
    -- TODO: check vibe
    ⊗rUnit-inv : GpdEndoTrans (F) (F ⨾₀ Id)
    ⊗rUnit-inv = mkEndoTrans raw (fromStrict {F = F} {F ⨾₀ Id} {α = raw} strictGoal)
      where
      -- TODO: check vibe
      raw : WildNatTrans HGpdRaw HGpdRaw (GpdEndo.str (F)) (GpdEndo.str (F ⨾₀ Id))
      raw .N-ob _ = idfun _
      raw .N-hom _ = refl

      -- TODO: check vibe
      strictGoal : IsGpdEndoTrans {F = F} {F ⨾₀ Id} raw
      strictGoal .N-hom-id {x} = reassoc!
      strictGoal .N-hom-seq f g = reassoc!

    -- TODO: check vibe
    ⊗rUnit-isIs : wildIsIso {C = GpdEndoWildCat}
      {x = F ⨾₀ Id} {y = F} (⊗rUnit-ob F)
    ⊗rUnit-isIs = record
      { inv' = ⊗rUnit-inv
      ; sect = GpdEndoTrans≡ {F = F} {G = F}
          {α = compPseudonatTrans {F = F} {F ⨾₀ Id} {F} ⊗rUnit-inv (⊗rUnit-ob F)}
          {β = idPseudonatTrans (F)}
          refl λ _ → sym (lUnit refl)
      ; retr = GpdEndoTrans≡ {F = F ⨾₀ Id} {G = F ⨾₀ Id}
          {α = compPseudonatTrans {F = F ⨾₀ Id} {F} {F ⨾₀ Id} (⊗rUnit-ob F) ⊗rUnit-inv}
          {β = idPseudonatTrans (F ⨾₀ Id)}
          refl λ _ → sym (lUnit refl)
      }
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
      N-ob = ⊗rUnit-ob
      N-hom = ⊗rUnit-hom
    isIs = ⊗rUnit-isIs
-- END VIBE
