open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Functor
open import Cubical.LU2C.Pseudofunctor 

module Cubical.LU2C.GpdEndo.Constructions.Comp1 (ℓ : Level) where

open import Prelude.Shapes using (Triangle; Hex)
open import Cubical.WildCat.AsLU2C.Instances
  renaming (_⋆_ to infixr 15 _⋆_)

-- BEGIN VIBE
open import Cubical.WildCat.Base using (WildCat)
open import Cubical.LU2C.Base
-- END VIBE
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.Constructions.Comp0 ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.Instances.Groupoids ℓ

import Cubical.WildCat.AsLU2C.Functor.Notation as NotF

open GpdEndo using () renaming (str to ⟨_⟩)

-- BEGIN VIBE
open Not2C HGpd
-- END VIBE

module _ {F F′ G G′ : GpdEndo}
  (α : GpdEndoTrans F F′)
  (β : GpdEndoTrans G G′)
  where

  private module F = GpdEndo F
  private module F′ = GpdEndo F′
  private module G = GpdEndo G
  private module G′ = GpdEndo G′
  private FG = compEndoWild F G
  private F′G′ = compEndoWild F′ G′
  private module FG = NotF FG
  private module F′G′ = NotF F′G′

  open F using (F₀; F₁; F₂)
  open F′ using () renaming 
    ( F₀ to F′₀
    ; F₁ to F′₁
    ; F₂ to F′₂
    )
  open G using () renaming 
    ( F₀ to G₀
    ; F₁ to G₁
    ; F₂ to G₂
    )
  open G′ using () renaming 
    ( F₀ to G′₀
    ; F₁ to G′₁
    ; F₂ to G′₂
    )
  open FG using () renaming 
    ( F₀ to FG₀
    ; F₁ to FG₁
    ; F₂ to FG₂
    )
  open F′G′ using () renaming 
    ( F₀ to F′G′₀
    ; F₁ to F′G′₁
    ; F₂ to F′G′₂
    )

  private module α = GpdEndoTrans α
  private module β = GpdEndoTrans β

  open α using () renaming (N-ob to α₀; N-hom to α□)
  open β using () renaming (N-ob to β₀; N-hom to β□)

  private module Goal where
    open import Prelude.ExtraGpdLaws
    -- BEGIN VIBE
    open import Reflection.Reassoc
    -- END VIBE
    open import Cubical.LU2C.GpdEndo.Constructions.Comp1.Coherence ℓ
    open import Cubical.WildCat.AsLU2C.NaturalTransformation.Properties
      {F = G.str} {G = G′.str} using (N-hom-nat)

    -- BEGIN VIBE
    opaque
      unfolding Pseudofunctor.str _⨾₀_

      N-ob 
        N-ob′ 
        : ∀ x → HGpd [ FG₀ x , F′G′₀ x ]

      N-ob x = G₁ (α₀ x) ⋆ β₀ (F′₀ x)
      N-ob′ x = β₀ (F₀ x) ⋆ G′₁ (α₀ x)

      N-ob-uniq : ∀ x → N-ob x ≡ N-ob′ x
      N-ob-uniq x = β□ (α₀ x)

      N-hom : ∀ {x y} (f : HGpd [ x , y ])
        → FG₁ f ⋆ N-ob y ≡ N-ob x ⋆ F′G′₁ f
      N-hom {x} {y} f =
        G.F□ (α□ f) ▹ β₀ (F′₀ y)
        ∙ G₁ (α₀ x) ◃ β□ (F′₁ f)

      N-hom′ : ∀ {x y} (f : HGpd [ x , y ])
        → FG₁ f ⋆ N-ob′ y ≡ N-ob′ x ⋆ F′G′₁ f
      N-hom′ {x} {y} f = 
        β□ (F₁ f) ▹ G′₁ (α₀ y) 
        ∙ β₀ (F₀ x) ◃ G′.F□ (α□ f) 

      -- They will be equal over N-ob-uniq

      str : WildNatTrans _ _ ⟨ F ⨾₀ G ⟩ ⟨ F′ ⨾₀ G′ ⟩
      str = record where
        N-ob = N-ob
        N-hom = N-hom

      -- BEGIN VIBE
      -- TODO: check vibe
      strictGoal : IsGpdEndoTrans str
      strictGoal = record where
        N-hom-id {x} =
          N-hom {x} {x} id
          ∙ N-ob x ◃ F′G′.F-id {x}
              ≡⟨ reassoc! ⟩
          G.F□ (α□ {x} {x} id) ▹ β₀ (F′₀ x)
          ∙ G₁ (α₀ x) ◃ ((β□ (F′₁ id) ∙ β₀ (F′₀ x) ◃ G′₂ F′.F-id)
            ∙ β₀ (F′₀ x) ◃ G′.F-id)
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (∙r N-hom-nat (β .fst) F′.F-id) ⟩
          G.F□ (α□ id) ▹ β₀ (F′₀ x)
          ∙ G₁ (α₀ x) ◃ ((G₂ F′.F-id ▹ β₀ (F′₀ x) ∙ β□ id)
            ∙ β₀ (F′₀ x) ◃ G′.F-id)
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (sym assoc-inf) ⟩
          G.F□ (α□ id) ▹ β₀ (F′₀ x)
          ∙ G₁ (α₀ x) ◃ (G₂ F′.F-id ▹ β₀ (F′₀ x)
            ∙ β□ id ∙ β₀ (F′₀ x) ◃ G′.F-id)
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (∙l β.N-hom-id) ⟩
          G.F□ (α□ id) ▹ β₀ (F′₀ x)
          ∙ G₁ (α₀ x) ◃ (G₂ F′.F-id ▹ β₀ (F′₀ x)
            ∙ G.F-id ▹ β₀ (F′₀ x))
              ≡⟨ reassoc! ⟩
          (G.F□ (α□ id) ∙ G₁ (α₀ x) ◃ (G₂ F′.F-id ∙ G.F-id))
          ▹ β₀ (F′₀ x)
              ≡⟨ cong (_▹ β₀ (F′₀ x)) (map-id {F = F} {F′} α G {x}) ⟩
          FG.F-id {x} ▹ N-ob x
              ∎

      -- TODO: check vibe
        N-hom-seq {x} {y} {z} f g =
          N-hom {x} {z} (f ⋆ g) ∙ N-ob x ◃ F′G′.F-seq {x} {y} {z} f g
              ≡⟨ reassoc! ⟩
          G.F□ (α□ (f ⋆ g)) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ ((β□ (F′₁ (f ⋆ g)) ∙ β₀ (F′₀ x) ◃ G′₂ (F′.F-seq f g))
            ∙ β₀ (F′₀ x) ◃ G′.F-seq (F′₁ f) (F′₁ g))
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (∙r N-hom-nat (β .fst) (F′.F-seq f g)) ⟩
          G.F□ (α□ (f ⋆ g)) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ ((G₂ (F′.F-seq f g) ▹ β₀ (F′₀ z) ∙ β□ (F′₁ f ⋆ F′₁ g))
            ∙ β₀ (F′₀ x) ◃ G′.F-seq (F′₁ f) (F′₁ g))
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (sym assoc-inf) ⟩
          G.F□ (α□ (f ⋆ g)) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ (G₂ (F′.F-seq f g) ▹ β₀ (F′₀ z)
            ∙ β□ (F′₁ f ⋆ F′₁ g) ∙ β₀ (F′₀ x) ◃ G′.F-seq (F′₁ f) (F′₁ g))
              ≡⟨ ∙l cong (G₁ (α₀ x) ◃_) (∙l β.N-hom-seq (F′₁ f) (F′₁ g)) ⟩
          G.F□ (α□ (f ⋆ g)) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ (G₂ (F′.F-seq f g) ▹ β₀ (F′₀ z)
            ∙ G.F-seq (F′₁ f) (F′₁ g) ▹ β₀ (F′₀ z)
            ∙ G₁ (F′₁ f) ◃ β□ (F′₁ g) ∙ β□ (F′₁ f) ▹ G′₁ (F′₁ g))
              ≡⟨ reassoc! ⟩
          (G.F□ (α□ (f ⋆ g))
            ∙ G₁ (α₀ x) ◃ (G₂ (F′.F-seq f g) ∙ G.F-seq (F′₁ f) (F′₁ g))) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ G₁ (F′₁ f) ◃ β□ (F′₁ g)
          ∙ G₁ (α₀ x) ◃ β□ (F′₁ f) ▹ G′₁ (F′₁ g)
              ≡⟨ ∙r cong (_▹ β₀ (F′₀ z)) (map-seq {F = F} {F′} α G f g) ⟩
          (FG.F-seq {x} {y} {z} f g ▹ G₁ (α₀ z)
            ∙ G₁ (F₁ f) ◃ G.F□ (α□ g) ∙ G.F□ (α□ f) ▹ G₁ (F′₁ g)) ▹ β₀ (F′₀ z)
          ∙ G₁ (α₀ x) ◃ G₁ (F′₁ f) ◃ β□ (F′₁ g)
          ∙ G₁ (α₀ x) ◃ β□ (F′₁ f) ▹ G′₁ (F′₁ g)
              ≡⟨ reassoc! ⟩
          FG.F-seq {x} {y} {z} f g ▹ G₁ (α₀ z) ▹ β₀ (F′₀ z)
          ∙ G₁ (F₁ f) ◃ G.F□ (α□ g) ▹ β₀ (F′₀ z)
          ∙ (G.F□ (α□ f) ▹ G₁ (F′₁ g) ▹ β₀ (F′₀ z)
            ∙ G₁ (α₀ x) ◃ G₁ (F′₁ f) ◃ β□ (F′₁ g))
          ∙ G₁ (α₀ x) ◃ β□ (F′₁ f) ▹ G′₁ (F′₁ g)
              ≡⟨ ∙l ∙l ∙r sym (whisk-interchange (G.F□ (α□ f)) (β□ (F′₁ g))) ⟩
          FG.F-seq {x} {y} {z} f g ▹ G₁ (α₀ z) ▹ β₀ (F′₀ z)
          ∙ G₁ (F₁ f) ◃ G.F□ (α□ g) ▹ β₀ (F′₀ z)
          ∙ (G₁ (F₁ f) ◃ G₁ (α₀ y) ◃ β□ (F′₁ g)
            ∙ G.F□ (α□ f) ▹ β₀ (F′₀ y) ▹ G′₁ (F′₁ g))
          ∙ G₁ (α₀ x) ◃ β□ (F′₁ f) ▹ G′₁ (F′₁ g)
              ≡⟨ reassoc! ⟩
          FG.F-seq {x} {y} {z} f g ▹ N-ob z
          ∙ FG₁ {x} {y} f ◃ N-hom {y} {z} g
          ∙ N-hom {x} {y} f ▹ F′G′₁ {y} {z} g
              ∎
      -- END VIBE
    -- END VIBE

  opaque
    unfolding Goal.str

    -- BEGIN VIBE
    -- TODO: check vibe
    _⨾₁_ : GpdEndoTrans (F ⨾₀ G) (F′ ⨾₀ G′)
    _⨾₁_ = Goal.str , GpdEndoTransConv.fromStrict Goal.strictGoal
    -- END VIBE
