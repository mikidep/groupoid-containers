open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Functor.Instances.GpdEndoComp using (compWild)

module Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit 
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
    ⊗lUnit-ob : GpdEndoTrans (Id ⨾₀ F) (F)
    ⊗lUnit-ob = mkEndoTrans raw (fromStrict {F = Id ⨾₀ F} {F} {α = raw} strictGoal)
      where
      -- TODO: check vibe
      raw : WildNatTrans HGpdRaw HGpdRaw (GpdEndo.str (Id ⨾₀ F)) (GpdEndo.str (F))
      raw .N-ob _ = idfun _
      raw .N-hom _ = refl

      -- TODO: check vibe
      strictGoal : IsGpdEndoTrans {F = Id ⨾₀ F} {F} raw
      strictGoal .N-hom-id {x} = reassoc!
      strictGoal .N-hom-seq f g = reassoc!
  -- END VIBE

module _ {F G : GpdEndo} (α : GpdEndoTrans F G) where
  open GpdEndoTrans {F = F} {G} α using ()
    renaming (N-ob to α₀; N-hom to α□)

  private
    λ₀ = ⊗lUnit-ob
    module F = GpdEndo F
    module G = GpdEndo G

  open NotHGpd
  open NotWC GpdEndoWildCat

  -- BEGIN VIBE
  opaque
    unfolding GpdEndo.str functorParts mkPseudofunctor _⨾₀_ mkEndoTrans transParts mkPseudonatTrans GpdEndoTrans.parts _⨾₁_ ⊗lUnit-ob Id idPseudonatTrans compPseudonatTrans
    -- TODO: check vibe
    ⊗lUnit-hom : 
      _⋆_ {x = Id ⨾₀ F} {Id ⨾₀ G} {G} 
        (_⨾₁_ {F = Id} {Id} {F} {G} (idPseudonatTrans Id) α) 
        (λ₀ G) 
      ≡ _⋆_ {x = Id ⨾₀ F} {F} {G} (λ₀ F) α
    ⊗lUnit-hom = GpdEndoTrans≡ {F = Id ⨾₀ F} {G} 
      (funExt λ x → F.F-id ▹ α₀ x) 
      λ f → compPath→Square (aux f)
      where
      -- BEGIN VIBE
      -- TODO: check vibe
      aux : ∀ {x y} (f : HGpdRaw [ x , y ])
        → F.F₁ f ◃ F.F-id ▹ α₀ y ∙ refl ∙ α□ f
        ≡ ((F.F□ {f = f} {id} {id} {f} refl ▹ α₀ y
          ∙ F.F₁ id ◃ α□ f) ∙ refl)
        ∙ F.F-id ▹ α₀ x ▹ G.F₁ f
      aux {x} {y} f =
        F.F₁ f ◃ F.F-id ▹ α₀ y
        ∙ refl ∙ α□ f
            ≡⟨ ∙r cong (_▹ α₀ y) (F.F-IdR f) ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ refl ∙ α□ f
            ≡⟨ ∙l ∙r sym (rCancel (F.F-seq id f ▹ α₀ y)) ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ (F.F-seq id f ▹ α₀ y ∙ sym (F.F-seq id f) ▹ α₀ y)
        ∙ α□ f
            ≡⟨ ∙l ∙r ∙l cong (_▹ α₀ y) (sym (F.F-IdL f)) ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ (F.F-seq id f ▹ α₀ y ∙ F.F-id ▹ F.F₁ f ▹ α₀ y)
        ∙ α□ f
            ≡⟨ reassoc! ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ F.F-seq id f ▹ α₀ y
        ∙ (F.F-id ▹ F.F₁ f ▹ α₀ y ∙ α□ f)
            ≡⟨ ∙l ∙l sym (whisk-interchange (F.F-id {x = x .fst}) (α□ f)) ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ F.F-seq id f ▹ α₀ y
        ∙ (F.F₁ id ◃ α□ f ∙ F.F-id ▹ α₀ x ▹ G.F₁ f)
            ≡⟨ reassoc! ⟩
        ((F.F□ {f = f} {id} {id} {f} refl ▹ α₀ y
          ∙ F.F₁ id ◃ α□ f) ∙ refl)
        ∙ F.F-id ▹ α₀ x ▹ G.F₁ f
            ∎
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
    unfolding GpdEndo.str functorParts mkPseudofunctor _⨾₀_ mkEndoTrans transParts mkPseudonatTrans GpdEndoTrans.parts ⊗lUnit-ob Id idPseudonatTrans compPseudonatTrans
    -- TODO: check vibe
    ⊗lUnit-inv : GpdEndoTrans (F) (Id ⨾₀ F)
    ⊗lUnit-inv = mkEndoTrans raw (fromStrict {F = F} {Id ⨾₀ F} {α = raw} strictGoal)
      where
      -- TODO: check vibe
      raw : WildNatTrans HGpdRaw HGpdRaw (GpdEndo.str (F)) (GpdEndo.str (Id ⨾₀ F))
      raw .N-ob _ = idfun _
      raw .N-hom _ = refl

      -- TODO: check vibe
      strictGoal : IsGpdEndoTrans {F = F} {Id ⨾₀ F} raw
      strictGoal .N-hom-id {x} = reassoc!
      strictGoal .N-hom-seq f g = reassoc!

    -- TODO: check vibe
    ⊗lUnit-isIs : wildIsIso {C = GpdEndoWildCat}
      {x = Id ⨾₀ F} {y = F} (⊗lUnit-ob F)
    ⊗lUnit-isIs = record
      { inv' = ⊗lUnit-inv
      ; sect = GpdEndoTrans≡ {F = F} {G = F}
          {α = compPseudonatTrans {F = F} {Id ⨾₀ F} {F} ⊗lUnit-inv (⊗lUnit-ob F)}
          {β = idPseudonatTrans (F)}
          refl λ _ → sym (lUnit refl)
      ; retr = GpdEndoTrans≡ {F = Id ⨾₀ F} {G = Id ⨾₀ F}
          {α = compPseudonatTrans {F = Id ⨾₀ F} {F} {Id ⨾₀ F} (⊗lUnit-ob F) ⊗lUnit-inv}
          {β = idPseudonatTrans (Id ⨾₀ F)}
          refl λ _ → sym (lUnit refl)
      }
  -- END VIBE

-- BEGIN VIBE
opaque
  unfolding compWild
  -- TODO: check vibe
  ⊗lUnit : WildNatIso GpdEndoWildCat GpdEndoWildCat
    (restrFunctorₗ compWild Id)
    (idWildFunctor GpdEndoWildCat)
  ⊗lUnit = record where
    trans = record where
      N-ob = ⊗lUnit-ob
      N-hom = ⊗lUnit-hom
    isIs = ⊗lUnit-isIs
-- END VIBE
