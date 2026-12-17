
open import Cubical.Foundations.Prelude

open import Cubical.LU2C.Base
open import Cubical.WildCat.AsLU2C.Instances

module Cubical.LU2C.GpdEndo.NatTrans.Constructions (ℓ : Level) where

open import Cubical.WildCat.Functor hiding (compWildNatTrans)

open import Cubical.LU2C.Pseudofunctor.NatTrans.Base

open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ

open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws

open import Reflection.Reassoc

-- BEGIN VIBE
open Not2C HGpd
-- END VIBE

private ⟨_⟩ = GpdEndo.str

open GpdEndoTransConv

module _ (F : GpdEndo) where
  -- this and the other are here because they are stricter
  -- than the general counterpart
  idWildNatTrans : WildNatTrans _ _ ⟨ F ⟩ ⟨ F ⟩
  idWildNatTrans = record where
    N-ob X = idfun _
    N-hom _ = refl
  -- {-# INLINE idWildNatTrans #-}

  -- BEGIN VIBE
  -- TODO: check vibe
  idGpdEndoTrans : GpdEndoTrans F F
  idGpdEndoTrans = idWildNatTrans , fromStrict record where
      N-hom-id {x} = sym (lUnit _)
      N-hom-seq f g = reassoc!
  -- END VIBE

module _ {F G H : GpdEndo}
  (α : GpdEndoTrans F G)
  (β : GpdEndoTrans G H) where

  private module F = GpdEndo F
  private module G = GpdEndo G
  private module H = GpdEndo H
  private module α = GpdEndoTrans α
  private module β = GpdEndoTrans β

  open F using (F₀; F₁; F₂)
  open G using () renaming 
    ( F₀ to G₀
    ; F₁ to G₁
    ; F₂ to G₂
    )
  open H using () renaming
    ( F₀ to H₀
    ; F₁ to H₁
    ; F₂ to H₂
    )
  open α using () renaming (N-ob to α₀; N-hom to α□)
  open β using () renaming (N-ob to β₀; N-hom to β□)

  compWildNatTrans : WildNatTrans _ _ ⟨ F ⟩ ⟨ H ⟩
  compWildNatTrans = record where
    N-ob x = α₀ x ⋆ β₀ x
    N-hom {x} {y} f = α□ f ▹ β₀ y ∙ α₀ x ◃ β□ f
  -- {-# INLINE compWildNatTrans #-}

  -- BEGIN VIBE
  -- Component projections compute without the coherence witness. Keeping
  -- it opaque avoids expanding this proof when comparing nested composites.
  private opaque
    -- TODO: check vibe
    coherence : IsGpdEndoTrans {F = F} {H} compWildNatTrans
    coherence = record where
      N-hom-id {x} =
          (α□ id ▹ β₀ x ∙ α₀ x ◃ β□ id) ∙ α₀ x ◃ β₀ x ◃ H.F-id
        ≡⟨ reassoc! ⟩
          α□ id ▹ β₀ x ∙ α₀ x ◃ (β□ id ∙ β₀ x ◃ H.F-id)
        ≡⟨ ∙l cong (α₀ x ◃_) (β.N-hom-id) ⟩
          α□ id ▹ β₀ x ∙ α₀ x ◃ G.F-id ▹ β₀ x
        ≡⟨ reassoc! ⟩
          (α□ id ∙ α₀ x ◃ G.F-id) ▹ β₀ x
        ≡⟨ cong (_▹ β₀ x) (α.N-hom-id) ⟩
          F.F-id ▹ α₀ x ▹ β₀ x
        ∎
      N-hom-seq {x} {y} {z} f g =
          (α□ (f ⋆ g) ▹ β₀ z ∙ α₀ x ◃ β□ (f ⋆ g))
          ∙ α₀ x ◃ β₀ x ◃ H.F-seq f g
        ≡⟨ reassoc! ⟩
          α□ (f ⋆ g) ▹ β₀ z
          ∙ α₀ x ◃ (β□ (f ⋆ g) ∙ β₀ x ◃ H.F-seq f g)
        ≡⟨ ∙l cong (α₀ x ◃_) (β.N-hom-seq f g) ⟩
          α□ (f ⋆ g) ▹ β₀ z
          ∙ α₀ x ◃ (G.F-seq f g ▹ β₀ z
            ∙ G₁ f ◃ β□ g ∙ β□ f ▹ H₁ g)
        ≡⟨ reassoc! ⟩
          (α□ (f ⋆ g) ∙ α₀ x ◃ G.F-seq f g) ▹ β₀ z
          ∙ α₀ x ◃ G₁ f ◃ β□ g
          ∙ α₀ x ◃ β□ f ▹ H₁ g
        ≡⟨ ∙r cong (_▹ β₀ z) (α.N-hom-seq f g) ⟩
          (F.F-seq f g ▹ α₀ z 
            ∙ F₁ f ◃ α□ g ∙ α□ f ▹ G₁ g) ▹ β₀ z
          ∙ α₀ x ◃ G₁ f ◃ β□ g
          ∙ α₀ x ◃ β□ f ▹ H₁ g
        ≡⟨ reassoc! ⟩
          F.F-seq f g ▹ α₀ z ▹ β₀ z
          ∙ F₁ f ◃ α□ g ▹ β₀ z
          ∙ (α□ f ▹ G₁ g ▹ β₀ z ∙ α₀ x ◃ G₁ f ◃ β□ g)
          ∙ α₀ x ◃ β□ f ▹ H₁ g
        ≡⟨ ∙l ∙l ∙r sym (whisk-interchange (α□ f) (β□ g)) ⟩
          F.F-seq f g ▹ α₀ z ▹ β₀ z
          ∙ F₁ f ◃ α□ g ▹ β₀ z
          ∙ (F₁ f ◃ α₀ y ◃ β□ g
            ∙ α□ f ▹ β₀ y ▹ H₁ g)
          ∙ α₀ x ◃ β□ f ▹ H₁ g
        ≡⟨ reassoc! ⟩
          F.F-seq f g ▹ α₀ z ▹ β₀ z
          ∙ F₁ f ◃ (α□ g ▹ β₀ z ∙ α₀ y ◃ β□ g)
          ∙ (α□ f ▹ β₀ y ∙ α₀ x ◃ β□ f) ▹ H₁ g
        ∎

  -- TODO: check vibe
  compGpdEndoTrans : GpdEndoTrans F H
  compGpdEndoTrans = compWildNatTrans , fromStrict coherence
  -- END VIBE
