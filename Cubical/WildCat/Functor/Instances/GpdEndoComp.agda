open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.WildCat.Product
open import Cubical.WildCat.Functor

module Cubical.WildCat.Functor.Instances.GpdEndoComp (ℓ : Level) where

open import Cubical.WildCat.Instances.GpdEndo ℓ

open import Cubical.LU2C.GpdEndo.Constructions.Comp0 ℓ
open import Cubical.LU2C.GpdEndo.Constructions.Comp1 ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.Instances.Groupoids ℓ

open import Cubical.LU2C.Pseudofunctor.NatTrans.Path 
open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.WildCat.Base using (_[_,_])

open WildFunctor

open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Reflection.Reassoc
open import Cubical.WildCat.AsLU2C.Instances
open NotHGpd

import Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence as Coherence

-- BEGIN VIBE
-- TODO: check vibe
opaque
  unfolding _⨾₁_ foldET 
  compWild : WildFunctor (GpdEndoWildCat × GpdEndoWildCat) GpdEndoWildCat
  compWild .F-ob = uncurry _⨾₀_
  compWild .F-hom = uncurry _⨾₁_
  compWild .F-id {F , G} = PseudonatTrans≡ 
    (funExt λ x → G.F-id)
    λ f → compPath→Square (goal f)
    where
    module F = GpdEndo F
    module G = GpdEndo G
    open F using (F₀; F₁; F₂)
    open G using () renaming
      ( F₀ to G₀
      ; F₁ to G₁
      ; F₂ to G₂
      )
    -- TODO: check vibe
    goal : ∀ {x y} (f : HGpd[ x , y ])
      → G₁ (F₁ f) ◃ G.F-id ∙ refl
      ≡ ((sym (G.F-seq (F₁ f) id)
        ∙ refl ∙ G.F-seq id (F₁ f)) ∙ refl)
        ∙ G.F-id ▹ G₁ (F₁ f)
    goal {x} {y} f =
      G₁ (F₁ f) ◃ G.F-id ∙ refl
        ≡⟨ ∙r G.F-IdR (F₁ f) ⟩
      sym (G.F-seq (F₁ f) id) ∙ refl
        ≡⟨ ∙l sym (rCancel (G.F-seq id (F₁ f))) ⟩
      sym (G.F-seq (F₁ f) id)
      ∙ G.F-seq id (F₁ f)
      ∙ sym (G.F-seq id (F₁ f))
        ≡⟨ ∙l ∙l sym (G.F-IdL (F₁ f)) ⟩
      sym (G.F-seq (F₁ f) id)
      ∙ G.F-seq id (F₁ f)
      ∙ G.F-id ▹ G₁ (F₁ f)
        ≡⟨ reassoc! ⟩
      ((sym (G.F-seq (F₁ f) id)
        ∙ refl ∙ G.F-seq id (F₁ f)) ∙ refl)
      ∙ G.F-id ▹ G₁ (F₁ f)
        ∎
  compWild .F-seq (α , β) (α′ , β′) =
    PseudonatTrans≡ (funExt Comp.component) 
      λ {x} {y} f → compPath→Square (sym (Comp.goal {x} {y} f))
    where
    module Comp = Coherence.CompSeq α β α′ β′
    -- See notepad
-- END VIBE
