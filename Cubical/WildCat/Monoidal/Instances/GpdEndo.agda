{-# OPTIONS --allow-unsolved-metas #-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.Structure
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Product renaming (_×_ to ProdCat)
open import Cubical.WildCat.NaturalTransformation.Base

open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.WildCat.Functor.Instances.GpdEndoComp

open import Cubical.LU2C.Base 
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path 
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.Constructions.Id ℓ-zero
open import Cubical.LU2C.Instances.Groupoids ℓ-zero

open import Cubical.WildCat.Instances.GpdEndo 

module Cubical.WildCat.Monoidal.Instances.GpdEndo where

private module HGpd = LU2C HGpd
open NotHGpd

import Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit ℓ-zero as LUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit ℓ-zero as RUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ-zero as Assoc

open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Prelude.Reassoc
open import Reflection.Reassoc
-- BEGIN VIBE
open import Cubical.Foundations.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero using (GpdEndo; module GpdEndo)
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Reassoc using (triangle-ob-reassoc)
-- END VIBE

private
  MonoidalStrGpdEndo : MonoidalStr GpdEndoWildCat
  MonoidalStrGpdEndo = record where
    _⊗_ = compWild
    𝟙 = Id
    open LUnit using (⊗lUnit)
    open RUnit using (⊗rUnit)
    open Assoc using (⊗assoc)

open IsMonoidalWildCat
open import Cubical.WildCat.Functor
open WildNatTrans
open WildFunctor
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo

-- BEGIN VIBE
opaque
  unfolding LUnit.⊗lUnit LUnit.⊗lUnit-ob LUnit.⊗lUnit-isIs
    RUnit.⊗rUnit RUnit.⊗rUnit-ob RUnit.⊗rUnit-isIs
    Assoc.⊗assoc Assoc.⊗assoc-ob Assoc.⊗assoc-isIs compWild GpdEndoTrans.parts
  -- TODO: check vibe
  isMonoidalGpdEndo : IsMonoidalWildCat GpdEndoWildCat
  isMonoidalGpdEndo .mStr = MonoidalStrGpdEndo
  -- BEGIN VIBE
  -- TODO: check vibe
  isMonoidalGpdEndo .⊗triangle = makeNatTransPath
    (funExt (uncurry goal-ob))
    λ { {F , G} {F′ , G′} (α , β) →
      compPath→Square (goal-hom {F} {G} {F′} {G′} α β) }
    where
    -- TODO: check vibe
    goal-ob : (F G : GpdEndo)
      → ⊗triangleₗ .N-ob (F , G) ≡ ⊗triangleᵣ .N-ob (F , G)
    -- END VIBE
    goal-ob F G = GpdEndoTrans≡ 
      {F = ⊗triangleₗₗ .F-ob (F , G)}
      {G = compWild .F-ob (F , G)}
      refl 
      -- BEGIN VIBE
      -- TODO: check vibe
      λ {x} {y} f → Square→compPath 
        let 
          goal = 
            sym (refl ∙ G.F-seq (F₁ f) id) ∙ refl ∙ refl ∙ G.F-seq id (F₁ f) 
                ≡⟨ ? ⟩ 
            (sym (G.F-seq (F₁ f) id) ∙ refl ∙ G.F-seq id (F₁ f)) ∙ refl
                ∎
        in goal
        -- let
        --   goal : sym (G.F-seq (F.F₁ f) id) ∙ refl ∙ refl ∙ G.F-seq id (F.F₁ f) 
        --     ≡ (sym (G.F-seq (F.F₁ f) id) ∙ refl ∙ G.F-seq id (F.F₁ f)) ∙ refl
        --   sq : sym (refl ∙ G.F-seq (F.F₁ f) id) ∙ refl ∙ refl ∙ G.F-seq id (F.F₁ f) 
        --     ≡ (sym (G.F-seq (F.F₁ f) id) ∙ refl ∙ G.F-seq id (F.F₁ f)) ∙ refl
        --   sq = ∙r cong sym (sym (lUnit _)) ∙ ?
        -- in sq 
        -- refl ∙ (sym (G.F-seq (F.F₁ f) id) ∙ refl ∙ G.F-seq id (F.F₁ f)) ∙ refl
        --     ≡⟨ triangle-ob-reassoc (G.F-seq (F.F₁ f) id) (G.F-seq id (F.F₁ f)) ⟩
        -- ((sym (G.F-seq (F.F₁ f) id) ∙ refl) ∙ refl ∙ refl ∙ G.F-seq id (F.F₁ f)) ∙ refl
        --     ≡⟨ ∙r ∙r sym (symDistr refl (G.F-seq (F.F₁ f) id)) ⟩
        -- (sym (refl ∙ G.F-seq (F.F₁ f) id) ∙ refl ∙ refl ∙ G.F-seq id (F.F₁ f)) ∙ refl
        --     ∎
      where
      module F = GpdEndo F
      module G = GpdEndo G
      open F using (F₀; F₁; F₂)
      -- END VIBE

    -- BEGIN VIBE
    open NotWC GpdEndoWildCat

    -- TODO: check vibe
    goal-hom : ∀ {F G F′ G′ : GpdEndo}
      (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′)
      → (⊗triangleₗₗ .F-hom (α , β) ◃ goal-ob F′ G′)
        ∙ ⊗triangleᵣ .N-hom (α , β)
      ≡ ⊗triangleₗ .N-hom (α , β)
        ∙ (goal-ob F G ▹ compWild .F-hom (α , β))
    goal-hom {F} {G} {F′} {G′} α β = {! !}
    -- END VIBE

  isMonoidalGpdEndo .⊗pentagon = {! !}
-- END VIBE



--   isMonoidalGpdEndo : IsMonoidalWildCat GpdEndoWildCat
--   isMonoidalGpdEndo .⊗triangle F G = PseudonatTrans≡ $ makeNatTransPath refl 
--     λ {x y : HGpd.ob} (f : HGpd [ x , y ]) → 
--       refl 
--       ∙ (sym (G.F-seq (F₁ f) id) 
--         ∙ refl ∙ G.F-seq id (F₁ f)) 
--       ∙ refl
--     ≡⟨ reass₁ f ⟩
--       ((sym (G.F-seq (F₁ f) id) ∙ refl) ∙ refl ∙ refl ∙ G.F-seq id (F₁ f)) 
--       ∙ refl
--     ≡⟨ ∙r ∙r sym (symDistr _ _) ⟩
--       (sym (refl ∙ G.F-seq (F₁ f) id) ∙ refl ∙ refl ∙ G.F-seq id (F₁ f)) 
--       ∙ refl
--     ∎
--     where
--     module F = Copresheaf F
--     module G = Copresheaf G
--     open F using (F₁)
--     reass₁ : ∀ {x y : HGpd.ob} (f : HGpd [ x , y ]) → _
--     reass₁ f = reassoc 
--       ( refl′ 
--       ∙′ (↑ sym (G.F-seq (F₁ f) id) 
--         ∙′ refl′ 
--         ∙′ ↑ G.F-seq id (F₁ f)) 
--       ∙′ refl′ )
--       ( ((↑ sym (G.F-seq (F₁ f) id) 
--           ∙′ refl′) 
--         ∙′ refl′ ∙′ refl′ 
--         ∙′ ↑ G.F-seq id (F₁ f)) 
--       ∙′ refl′ )
--       refl
--   isMonoidalGpdEndo .⊗pentagon F G H K = PseudonatTrans≡ $ makeNatTransPath 
--     (funExt λ X →
--       _ ◃ K.F-id
--       ∙ K₂ (H₂ (G.F-id))
--       ∙ K₂ (H.F-id)
--       ∙ K.F-id) 
--     {! !}
--     where
--     module F = Copresheaf F
--     module G = Copresheaf G
--     module H = Copresheaf H
--     module K = Copresheaf K
--     open G using () renaming (F₁ to G₁; F₂ to G₂)
--     open H using () renaming (F₁ to H₁; F₂ to H₂)
--     open K using () renaming (F₁ to K₁; F₂ to K₂)
--
-- MonoidalGpdEndo : MonoidalWildCat _ _
-- MonoidalGpdEndo = GpdEndoWildCat , isMonoidalGpdEndo
