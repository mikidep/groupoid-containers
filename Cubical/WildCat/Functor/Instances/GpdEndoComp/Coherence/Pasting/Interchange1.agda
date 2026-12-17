-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.Foundations.Prelude

import Cubical.LU2C.GpdEndo.Base as Endos
import Cubical.LU2C.GpdEndo.NatTrans.Base as Trans
import Cubical.LU2C.Instances.Groupoids as Groupoids

open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Reflection.Reassoc
open import Cubical.WildCat.AsLU2C.Instances

-- Paste the two naturality squares, then compare their images under G.
--
-- a₀ ───── top ─────→ a₁
-- │ upper₀           │ upper₁
-- b₀ ──── middle ───→ b₁
-- │ lower₀           │ lower₁
-- c₀ ───── bottom ──→ c₁

module Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting.Interchange1 {ℓ : Level}
  (let open Groupoids ℓ
       open Not2C HGpd
       open Endos ℓ
       open Trans ℓ)
  {G G′ : GpdEndo}
  (β : GpdEndoTrans G G′)
  {a₀ b₀ c₀ a₁ b₁ c₁ : hGpd}
  (top : HGpd [ a₀ , a₁ ]) (middle : HGpd [ b₀ , b₁ ])
  (bottom : HGpd [ c₀ , c₁ ])
  (upper₀ : HGpd [ a₀ , b₀ ]) (lower₀ : HGpd [ b₀ , c₀ ])
  (upper₁ : HGpd [ a₁ , b₁ ]) (lower₁ : HGpd [ b₁ , c₁ ])
  (upper-square : top ⋆ upper₁ ≡ upper₀ ⋆ middle)
  (lower-square : middle ⋆ lower₁ ≡ lower₀ ⋆ bottom) where

module G = GpdEndo G
module G′ = GpdEndo G′
module β = GpdEndoTrans {F = G} {G′} β
open G using () renaming (F₁ to G₁; F₂ to G₂)
open G′ using () renaming (F₁ to G′₁; F₂ to G′₂)
open β using () renaming (N-ob to β₀; N-hom to β□)
open import Cubical.WildCat.AsLU2C.NaturalTransformation.Properties
  {F = G.str} {G = G′.str} using (N-hom-nat)

-- Move G's comparison past β's naturality square.
-- TODO: check vibe
interchange₁ :
    (sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
      ∙ G₂ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square) ▹ β₀ c₁
      ∙ G.F-seq (upper₀ ⋆ lower₀) bottom ▹ β₀ c₁
      ∙ G₁ (upper₀ ⋆ lower₀) ◃ β□ bottom)
    ∙ (G.F-seq upper₀ lower₀ ▹ β₀ c₀ ∙ G₁ upper₀ ◃ β□ lower₀) ▹ G′₁ bottom
  ≡ sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
    ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
    ∙ (G.F-seq upper₀ (middle ⋆ lower₁) ∙ G₁ upper₀ ◃ G₂ lower-square) ▹ β₀ c₁
    ∙ G₁ upper₀ ◃ β□ (lower₀ ⋆ bottom)
    ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
interchange₁ =
  (sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
    ∙ G₂ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square) ▹ β₀ c₁
    ∙ G.F-seq (upper₀ ⋆ lower₀) bottom ▹ β₀ c₁
    ∙ G₁ (upper₀ ⋆ lower₀) ◃ β□ bottom)
  ∙ (G.F-seq upper₀ lower₀ ▹ β₀ c₀ ∙ G₁ upper₀ ◃ β□ lower₀) ▹ G′₁ bottom
    ≡⟨ reassoc! ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ G.F-seq (upper₀ ⋆ lower₀) bottom ▹ β₀ c₁
  ∙ (G₁ (upper₀ ⋆ lower₀) ◃ β□ bottom ∙ G.F-seq upper₀ lower₀ ▹ β₀ c₀ ▹ G′₁ bottom)
  ∙ G₁ upper₀ ◃ β□ lower₀ ▹ G′₁ bottom
    ≡⟨ ∙l ∙l ∙l ∙l ∙r whisk-interchange (G.F-seq upper₀ lower₀) (β□ bottom) ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ G.F-seq (upper₀ ⋆ lower₀) bottom ▹ β₀ c₁
  ∙ (G.F-seq upper₀ lower₀ ▹ G₁ bottom ▹ β₀ c₁ ∙ G₁ upper₀ ◃ G₁ lower₀ ◃ β□ bottom)
  ∙ G₁ upper₀ ◃ β□ lower₀ ▹ G′₁ bottom
    ≡⟨ reassoc! ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ (G.F-seq (upper₀ ⋆ lower₀) bottom ∙ G.F-seq upper₀ lower₀ ▹ G₁ bottom) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ (G₁ lower₀ ◃ β□ bottom ∙ β□ lower₀ ▹ G′₁ bottom)
    ≡⟨ ∙l ∙l ∙l ∙r cong (_▹ β₀ c₁) (G.F-Assoc-comp {x = a₀} {b₀} {c₀} {c₁} upper₀ lower₀ bottom) ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ (G.F-seq upper₀ (lower₀ ⋆ bottom) ∙ G₁ upper₀ ◃ G.F-seq lower₀ bottom) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ (G₁ lower₀ ◃ β□ bottom ∙ β□ lower₀ ▹ G′₁ bottom)
    ≡⟨ reassoc! ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ G.F-seq upper₀ (lower₀ ⋆ bottom) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ (G.F-seq lower₀ bottom ▹ β₀ c₁ ∙ G₁ lower₀ ◃ β□ bottom ∙ β□ lower₀ ▹ G′₁ bottom)
    ≡⟨ ∙l ∙l ∙l ∙l cong (G₁ upper₀ ◃_) (sym (β.N-hom-seq {x = b₀} {c₀} {c₁} lower₀ bottom)) ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ G₂ (upper₀ ◃ lower-square) ▹ β₀ c₁
  ∙ G.F-seq upper₀ (lower₀ ⋆ bottom) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ (β□ (lower₀ ⋆ bottom) ∙ β₀ b₀ ◃ G′.F-seq lower₀ bottom)
    ≡⟨ reassoc! ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ (G₂ (upper₀ ◃ lower-square) ∙ G.F-seq upper₀ (lower₀ ⋆ bottom)) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ β□ (lower₀ ⋆ bottom)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ ∙l ∙l ∙r cong (_▹ β₀ c₁) (sym (G.F-seq-nat {x = a₀} {b₀} {c₁} refl lower-square)) ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ (G.F-seq upper₀ (middle ⋆ lower₁) ∙ G₁ upper₀ ◃ G₂ lower-square) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ β□ (lower₀ ⋆ bottom)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ∎
-- END VIBE
