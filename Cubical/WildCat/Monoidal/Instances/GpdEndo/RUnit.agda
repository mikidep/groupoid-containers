open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv

open import Cubical.WildCat.Base hiding (_[_,_])
open import Cubical.WildCat.Functor hiding (_$_)
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Functor.Instances.GpdEndoComp using (compWild)

module Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit 
  (ℓ : Level) where

open import Cubical.LU2C.Base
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

  ⊗rUnit-ob : GpdEndoTrans (F ⨾₀ Id) F
  ⊗rUnit-ob .fst .N-ob X = idfun _
  ⊗rUnit-ob .fst .N-hom f = refl
  ⊗rUnit-ob .snd = fromStrict {F = F ⨾₀ Id} {F} strictGoal
    where
    strictGoal : _
    strictGoal .N-hom-id {x} = reassoc!
    strictGoal .N-hom-seq f g = reassoc!

module _ {F G : GpdEndo} (α : GpdEndoTrans F G) where
  open GpdEndoTrans {F = F} {G} α using ()
    renaming (N-ob to α₀; N-hom to α□)

  private
    ρ₀ = ⊗rUnit-ob
    module F = GpdEndo F
    module G = GpdEndo G

  open NotHGpd
  open NotWC GpdEndoWildCat

  ⊗rUnit-hom :
    _⋆_ {x = F ⨾₀ Id} {G ⨾₀ Id} {G}
      (_⨾₁_ {F = F} {G} {Id} {Id} α (idPseudonatTrans Id))
      (ρ₀ G)
    ≡ _⋆_ {x = F ⨾₀ Id} {F} {G} (ρ₀ F) α
  -- BEGIN VIBE
  -- TODO: check vibe
  ⊗rUnit-hom = GpdEndoTrans≡ {F = F ⨾₀ Id} {G}
    refl λ {x} {y} f → naturality {x} {y} f
    where
    -- TODO: check vibe
    naturality : ∀ {x y} (f : HGpd [ x , y ])
      → (((refl ∙ α□ {x} {y} f ∙ refl) ∙ refl) ∙ refl) ≡ refl ∙ α□ {x} {y} f
    naturality f = reassoc!
  -- END VIBE

module _ (F : GpdEndo) where
  open WildNatTrans
  open IsGpdEndoTrans
  open GpdEndoTransConv
  open wildIsIso

  private module F = GpdEndo F

  ⊗rUnit-isIs : wildIsIso {C = GpdEndoWildCat}
    {x = F ⨾₀ Id} {y = F} (⊗rUnit-ob F)
  ⊗rUnit-isIs .inv' .fst .N-ob _ = idfun _
  ⊗rUnit-isIs .inv' .fst .N-hom _ = refl
  ⊗rUnit-isIs .inv' .snd = fromStrict {F = F} {F ⨾₀ Id} strictGoal
    where
    strictGoal : _
    strictGoal .N-hom-id {x} = reassoc!
    strictGoal .N-hom-seq f g = reassoc!
  ⊗rUnit-isIs .sect = GpdEndoTrans≡ {F = F} {G = F}
    refl λ f → reassoc!
  ⊗rUnit-isIs .retr = GpdEndoTrans≡ {F = F ⨾₀ Id} {G = F ⨾₀ Id}
    refl λ f → reassoc!

⊗rUnit : WildNatIso GpdEndoWildCat GpdEndoWildCat
  (restrFunctorᵣ compWild Id)
  (idWildFunctor GpdEndoWildCat)
⊗rUnit = record where
  trans = record where
    N-ob = ⊗rUnit-ob
    N-hom = ⊗rUnit-hom
  isIs = ⊗rUnit-isIs
