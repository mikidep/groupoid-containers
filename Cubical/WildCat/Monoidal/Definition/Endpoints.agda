open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Data.Sigma renaming (_×_ to _×'_)
open import Cubical.WildCat.Base
open import Cubical.WildCat.Monoidal.Definition.Structure
open import Cubical.WildCat.Product
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product.Functor

open import Cubical.WildCat.AsLU2C.Instances
open import Prelude.Reassoc using (Term; ↑_; _∙′_; cong′; sym′; embed)

module Cubical.WildCat.Monoidal.Definition.Endpoints
  {ℓ ℓ' : Level} {M : WildCat ℓ ℓ'} 
  (mStr : MonoidalStr M) where

open WildCat M using (ob)
open NotWC M
open MonoidalStr mStr
open WildNatTrans
open WildNatIso

private
  module ⊗ = WildFunctor _⊗_
  𝟙⊗_ = restrFunctorₗ _⊗_ 𝟙
  idF = idWildFunctor
  _⨾_ = comp-WildFunctor
  _⊗₀_ = curry (_⊗_ .WildFunctor.F-ob)
  infix 50 _⊗₁_
  infix 50 _⊗₂_
  _⊗₁_ = λ {x y} → curry (_⊗_ .WildFunctor.F-hom {x} {y})
  _⊗₂_ = λ {x y : ob ×' ob} {f g : (M × M) [ x , y ]} 
    (p : f .fst ≡ g .fst)
    (q : f .snd ≡ g .snd) → cong ⊗.F-hom (≡-× p q)

open WildNatTrans (trans ⊗lUnit)
  renaming (N-ob to ⊗lU₀; N-hom to ⊗lU□)
open WildNatTrans (trans ⊗rUnit)
  renaming (N-ob to ⊗rU₀; N-hom to ⊗rU□)
open WildNatTrans (trans ⊗assoc)
  renaming (N-ob to ⊗as₀; N-hom to ⊗as□)

⊗as₀⁻ : (c : ob ×' ob ×' ob) → M [ _ , _ ]
⊗as₀⁻ c = wildIsIso.inv' (isIs ⊗assoc c)

-- In the schematic composites below, 1_F is the 
-- identity natural transformation on F.

⊗triangleₗₗ = (idF M ×₁ 𝟙⊗_) ⨾ _⊗_

-- (E ◃ ⊗assoc) ⋆ ((⊗rUnit ×₂ 1_(idF M)) ▹ _⊗_)
-- where E(a , b) = (a , 𝟙 , b) and E(f , g) = (f , id , g).
-- BEGIN VIBE
-- TODO: check vibe
⊗triangleₗ-ob : ∀ ab → M [ ⊗triangleₗₗ .WildFunctor.F-ob ab , ⊗.F-ob ab ]
⊗triangleₗ-ob (a , b) = ⊗as₀ (a , 𝟙 , b) ⋆ ⊗rU₀ a ⊗₁ id

-- TODO: check vibe
⊗triangleₗ-pasting : ∀ {ab ab′} (fg : (M × M) [ ab , ab′ ]) →
  Term ((⊗triangleₗₗ .WildFunctor.F-hom fg) ⋆ ⊗triangleₗ-ob ab′)
    (⊗triangleₗ-ob ab ⋆ ⊗.F-hom fg)
⊗triangleₗ-pasting {(a , b)} {(a′ , b′)} (f , g) =
  sym′ (↑ ⋆Assoc _ _ _)
  ∙′ ↑ (⊗as□ (f , id , g) ▹ ⊗rU₀ a′ ⊗₁ id)
  ∙′ ↑ ⋆Assoc _ _ _
  ∙′ cong′ (⊗as₀ (a , 𝟙 , b) ⋆_) (sym′ (↑ ⊗.F-seq (f ⊗₁ id , g) (⊗rU₀ a′ , id))
    -- that's a whiskering below
    ∙′ ↑ (refl ⊗₂ ⋆IdR g)
    ∙′ ↑ (⊗rU□ f ⊗₂ sym (⋆IdL g))
    ∙′ ↑ ⊗.F-seq (⊗rU₀ a , id) (f , g))
  ∙′ sym′ (↑ ⋆Assoc _ _ _)

⊗triangleₗ : WildNatTrans (M × M) M ⊗triangleₗₗ _⊗_
⊗triangleₗ .N-ob = ⊗triangleₗ-ob
⊗triangleₗ .N-hom fg = embed (⊗triangleₗ-pasting fg)


-- (1_(idF M) ×₂ ⊗lUnit) ▹ _⊗_
-- Except that Id ×₁ Id ⨾ _⊗_ is not def. _⊗_
-- TODO: check vibe
⊗triangleᵣ-ob : ∀ ab → M [ ⊗triangleₗₗ .WildFunctor.F-ob ab , ⊗.F-ob ab ]
⊗triangleᵣ-ob (a , b) = id ⊗₁ ⊗lU₀ b

-- TODO: check vibe
⊗triangleᵣ-pasting : ∀ {ab ab′} (fg : (M × M) [ ab , ab′ ]) →
  Term ((⊗triangleₗₗ .WildFunctor.F-hom fg) ⋆ ⊗triangleᵣ-ob ab′)
    (⊗triangleᵣ-ob ab ⋆ ⊗.F-hom fg)
⊗triangleᵣ-pasting {(a , b)} {(a′ , b′)} (f , g) =
  sym′ (↑ ⊗.F-seq (f , id ⊗₁ g) (id , ⊗lU₀ b′))
  ∙′ ↑ (⋆IdR f ⊗₂ refl)
  ∙′ ↑ (sym (⋆IdL f) ⊗₂ ⊗lU□ g)
  ∙′ ↑ ⊗.F-seq (id , ⊗lU₀ b) (f , g)

⊗triangleᵣ : WildNatTrans (M × M) M ⊗triangleₗₗ _⊗_
⊗triangleᵣ .N-ob = ⊗triangleᵣ-ob
⊗triangleᵣ .N-hom fg = embed (⊗triangleᵣ-pasting fg)
-- END VIBE
  

M⁴ = M × (M × (M × M))

⊗pentagon-source : WildFunctor M⁴ M
⊗pentagon-source = (idF M ×₁ assocₗ _⊗_) ⨾ _⊗_

⊗pentagon-target : WildFunctor M⁴ M
⊗pentagon-target = (ProdAssoc ⨾ (_⊗_ ×₁ idF (M × M))) ⨾ assocᵣ _⊗_

-- ((1_(idF M) ×₂ ⊗assoc) ▹ _⊗_)
--   ⋆ ((P ◃ ⊗assoc) ⋆ (Q ◃ ((⊗assoc ×₂ 1_(idF M)) ▹ _⊗_)))
-- where P = idF M ×₁ (ProdAssoc ⨾ (_⊗_ ×₁ idF M)),
--       P(a , b , c , d) = (a , b ⊗ c , d),
-- and Q just regroups (a , b , c , d) as ((a , b , c) , d)
-- on both objects and morphisms.
-- BEGIN VIBE
-- TODO: check vibe
⊗pentagonₗ-ob : ∀ abcd → M
  [ ⊗pentagon-source .WildFunctor.F-ob abcd , ⊗pentagon-target .WildFunctor.F-ob abcd ]
⊗pentagonₗ-ob (a , b , c , d) =
  id ⊗₁ ⊗as₀ (b , c , d) ⋆
    (⊗as₀ (a , b ⊗₀ c , d) ⋆
      ⊗as₀ (a , b , c) ⊗₁ id)

-- TODO: check vibe
⊗pentagonₗ-pasting : ∀ {abcd abcd′} (fghk : M⁴ [ abcd , abcd′ ]) →
  Term ((⊗pentagon-source .WildFunctor.F-hom fghk) ⋆ ⊗pentagonₗ-ob abcd′)
    (⊗pentagonₗ-ob abcd ⋆ (⊗pentagon-target .WildFunctor.F-hom fghk))
⊗pentagonₗ-pasting {(a , b , c , d)} {(a′ , b′ , c′ , d′)} (f , g , h , k) =
  sym′ (↑ ⋆Assoc _ _ _)
  ∙′ cong′ (_⋆ (⊗as₀ (a′ , b′ ⊗₀ c′ , d′) ⋆ ⊗as₀ (a′ , b′ , c′) ⊗₁ id))
    (sym′ (↑ ⊗.F-seq (f , g ⊗₁ (h ⊗₁ k)) (id , ⊗as₀ (b′ , c′ , d′)))
    ∙′ ↑ (⋆IdR f ⊗₂ refl)
    ∙′ ↑ (sym (⋆IdL f) ⊗₂ ⊗as□ (g , h , k))
    ∙′ ↑ ⊗.F-seq (id , ⊗as₀ (b , c , d)) (f , (g ⊗₁ h) ⊗₁ k))
  ∙′ ↑ ⋆Assoc _ _ _
  ∙′ cong′ (id ⊗₁ ⊗as₀ (b , c , d) ⋆_) (sym′ (↑ ⋆Assoc _ _ _)
    ∙′ ↑ (⊗as□ (f , g ⊗₁ h , k) ▹ ⊗as₀ (a′ , b′ , c′) ⊗₁ id)
    ∙′ ↑ ⋆Assoc _ _ _
    ∙′ cong′ (⊗as₀ (a , b ⊗₀ c , d) ⋆_)
      (sym′ (↑ ⊗.F-seq (f ⊗₁ (g ⊗₁ h) , k) (⊗as₀ (a′ , b′ , c′) , id))
      ∙′ ↑ (refl ⊗₂ ⋆IdR k)
      ∙′ ↑ (⊗as□ (f , g , h) ⊗₂ sym (⋆IdL k))
      ∙′ ↑ ⊗.F-seq (⊗as₀ (a , b , c) , id) ((f ⊗₁ g) ⊗₁ h , k))
    ∙′ sym′ (↑ ⋆Assoc _ _ _))
  ∙′ sym′ (↑ ⋆Assoc _ _ _)

⊗pentagonₗ : WildNatTrans M⁴ M ⊗pentagon-source ⊗pentagon-target
⊗pentagonₗ .N-ob = ⊗pentagonₗ-ob
⊗pentagonₗ .N-hom fghk = embed (⊗pentagonₗ-pasting fghk)


-- ((idF M ×₁ (idF M ×₁ _⊗_)) ◃ ⊗assoc)
--   ⋆ ((ProdAssoc ⨾ (_⊗_ ×₁ idF (M × M))) ◃ ⊗assoc)
-- TODO: check vibe
⊗pentagonᵣ-ob : ∀ abcd → M
  [ ⊗pentagon-source .WildFunctor.F-ob abcd , ⊗pentagon-target .WildFunctor.F-ob abcd ]
⊗pentagonᵣ-ob (a , b , c , d) =
  ⊗as₀ (a , b , c ⊗₀ d) ⋆ ⊗as₀ (a ⊗₀ b , c , d)

-- TODO: check vibe
⊗pentagonᵣ-pasting : ∀ {abcd abcd′} (fghk : M⁴ [ abcd , abcd′ ]) →
  Term ((⊗pentagon-source .WildFunctor.F-hom fghk) ⋆ ⊗pentagonᵣ-ob abcd′)
    (⊗pentagonᵣ-ob abcd ⋆ (⊗pentagon-target .WildFunctor.F-hom fghk))
⊗pentagonᵣ-pasting {(a , b , c , d)} {(a′ , b′ , c′ , d′)} (f , g , h , k) =
  sym′ (↑ ⋆Assoc _ _ _)
  ∙′ ↑ (⊗as□ (f , g , h ⊗₁ k) ▹ ⊗as₀ (a′ ⊗₀ b′ , c′ , d′))
  ∙′ ↑ ⋆Assoc _ _ _
  ∙′ ↑ (⊗as₀ (a , b , c ⊗₀ d) ◃ ⊗as□ (f ⊗₁ g , h , k))
  ∙′ sym′ (↑ ⋆Assoc _ _ _)

⊗pentagonᵣ : WildNatTrans M⁴ M ⊗pentagon-source ⊗pentagon-target
⊗pentagonᵣ .N-ob = ⊗pentagonᵣ-ob
⊗pentagonᵣ .N-hom fghk = embed (⊗pentagonᵣ-pasting fghk)
-- END VIBE
  
