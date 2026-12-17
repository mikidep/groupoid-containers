-- BEGIN VIBE
open import Cubical.LU2C.Pseudofunctor using (module Pseudofunctor)
-- END VIBE
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

-- BEGIN VIBE
open import Cubical.WildCat.Base hiding (_[_,_])
-- END VIBE
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit
  (ℓ : Level) where

open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ using (compWild)

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ
-- END VIBE

open import Cubical.WildCat.AsLU2C.Instances
open import Prelude.Reassoc
open import Reflection.Reassoc
open import Prelude.ExtraGpdLaws

module _ (F : GpdEndo) where
  opaque
    -- BEGIN VIBE
    unfolding _⨾₀_ Pseudofunctor.str Id
    -- TODO: check vibe
    ⊗lUnit-ob : GpdEndoTrans (Id ⨾₀ F) (F)
    ⊗lUnit-ob = record where
      fst = record where
        N-ob _ = idfun _
        N-hom _ = refl
      snd = GpdEndoTransConv.fromStrict {F = (Id ⨾₀ F)} {G = F} record where
        N-hom-id {x} = reassoc!
        N-hom-seq f g = reassoc!
    -- END VIBE

private λ₀ = ⊗lUnit-ob

module _ {F G : GpdEndo} (α : GpdEndoTrans F G) where
  open GpdEndoTrans α using ()
    renaming (N-ob to α₀; N-hom to α□)

  private module F = GpdEndo F
  private module G = GpdEndo G

  -- BEGIN VIBE
  open Not2C HGpd
  -- END VIBE
  open NotWC GpdEndoWildCat

  opaque
    -- BEGIN VIBE
    unfolding _⨾₀_ _⨾₁_ ⊗lUnit-ob Id
    -- END VIBE
    ⊗lUnit-hom : (id ⨾₁ α) ⋆ λ₀ G ≡ λ₀ F ⋆ α
    ⊗lUnit-hom = PseudonatTrans≡   
      (funExt λ x → F.F-id ▹ α₀ x) 
      λ f → compPath→Square (aux f)
      where
      -- BEGIN VIBE
      -- TODO: check vibe
      aux : ∀ {x y} (f : HGpd [ x , y ])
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
            ≡⟨ ∙l ∙l sym (whisk-interchange (F.F-id {x = x}) (α□ f)) ⟩
        sym (F.F-seq f id) ▹ α₀ y
        ∙ F.F-seq id f ▹ α₀ y
        ∙ (F.F₁ id ◃ α□ f ∙ F.F-id ▹ α₀ x ▹ G.F₁ f)
            ≡⟨ reassoc! ⟩
        ((F.F□ {f = f} {id} {id} {f} refl ▹ α₀ y
          ∙ F.F₁ id ◃ α□ f) ∙ refl)
        ∙ F.F-id ▹ α₀ x ▹ G.F₁ f
            ∎

module _ (F : GpdEndo) where
  opaque
    unfolding _⨾₁_ ⊗lUnit-ob Id
    -- TODO: check vibe
    ⊗lUnit-inv : GpdEndoTrans F (Id ⨾₀ F)
    ⊗lUnit-inv = record where
      fst = record where
         N-ob _ = idfun _
         N-hom _ = refl
      snd = GpdEndoTransConv.fromStrict {F = F} {G = (Id ⨾₀ F)} record where
        N-hom-id {x} = reassoc!
        N-hom-seq f g = reassoc!
    -- END VIBE

    ⊗lUnit-isIs : wildIsIso 
      {C = GpdEndoWildCat} {x = Id ⨾₀ F} {F} 
      (λ₀ F)
    ⊗lUnit-isIs = record where
      inv' = ⊗lUnit-inv
      sect = PseudonatTrans≡
        {α = compGpdEndoTrans ⊗lUnit-inv (λ₀ F)}
        {β = idGpdEndoTrans F}
        refl λ _ → sym (lUnit refl)
      retr = PseudonatTrans≡  
        {α = compGpdEndoTrans (λ₀ F) ⊗lUnit-inv}
        {β = idGpdEndoTrans (Id ⨾₀ F)}
        refl λ _ → sym (lUnit refl)

-- BEGIN VIBE
opaque
  unfolding compWild
  ⊗lUnit : WildNatIso GpdEndoWildCat GpdEndoWildCat
    (restrFunctorₗ compWild Id)
    (idWildFunctor GpdEndoWildCat)
  ⊗lUnit = record where
    trans = record where
      N-ob = λ₀
      N-hom = ⊗lUnit-hom
    isIs = ⊗lUnit-isIs
-- END VIBE
