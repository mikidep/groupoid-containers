open import Cubical.Foundations.Prelude

module Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon where

open import Cubical.Foundations.Function

open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base

open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Pseudofunctor using (unfoldF; foldF)
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base using (unfoldT; foldT)
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path using (PseudonatTrans≡)
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero
open import Cubical.LU2C.GpdEndo.Constructions ℓ-zero

open import Cubical.WildCat.Instances.GpdEndo
import Cubical.WildCat.AsLU2C.Notation GpdEndoWildCat as Endo
open import Cubical.WildCat.Functor.Instances.GpdEndoComp
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure
open import Cubical.WildCat.Monoidal.Definition.Endpoints MonoidalStrGpdEndo
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ-zero as Assoc
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Pasting

open import Prelude.Square using (funExtSquare)
open import Prelude.Shapes.PathPasting
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Object as Ob
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon.Hom as Hm

open WildNatTrans
open WildFunctor

-- BEGIN VIBE
private
  open Ob.Object using (pentagon-ob)

  module _ {F F′ G G′ H H′ K K′ : GpdEndo}
    (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′)
    (γ : GpdEndoTrans H H′) (δ : GpdEndoTrans K K′) where
    private
      module Algebra = Hm.Hom {F = F} {F′} {G} {G′} {H} {H′} {K} {K′} α β γ δ

      from = F , G , H , K
      to = F′ , G′ , H′ , K′
      S = ⊗pentagon-source .F-ob from
      T = ⊗pentagon-target .F-ob to
      f = ⊗pentagon-source .F-hom {from} {to} (α , β , γ , δ)
      g = ⊗pentagon-target .F-hom {from} {to} (α , β , γ , δ)
      p = ⊗pentagonₗ .N-hom {from} {to} (α , β , γ , δ)
      q = ⊗pentagonᵣ .N-hom {from} {to} (α , β , γ , δ)
      r = f Endo.◃ pentagon-ob F′ G′ H′ K′
      s = pentagon-ob F G H K Endo.▹ g
      N₀ = λ (η : GpdEndoTrans S T) → unfoldT η .fst .N-ob
      src-pasting = ⊗pentagonₗ-pasting {from} {to} (α , β , γ , δ)
      tgt-pasting = ⊗pentagonᵣ-pasting {from} {to} (α , β , γ , δ)

    private
      -- TODO: check vibe
      actual : (X : LU2C.ob HGpd) → PastingFrame
      actual X = record
        { a₀₀ = N₀ (r i0) X ; a₀₁ = N₀ (s i0) X
        ; a₁₀ = N₀ (r i1) X ; a₁₁ = N₀ (s i1) X
        ; top = projectPasting (λ η → N₀ η X) src-pasting
        ; bottom = projectPasting (λ η → N₀ η X) tgt-pasting
        ; lhs = cong (λ η → N₀ η X) r ; rhs = cong (λ η → N₀ η X) s
        }

    private opaque
      unfolding compWild _⨾₀_ _⨾₁_ GpdEndo.str LU2C.str foldC
        unfoldF foldF unfoldT foldT foldET GpdEndoTrans.unfoldET
        idPseudonatTrans compPseudonatTrans Assoc.⊗assoc Assoc.⊗assoc-ob Assoc.⊗assoc-hom
        gpdEndo-id-left gpdEndo-id-right gpdEndo-associative-raw
        endoTransPath PseudonatTrans≡ Ob.Object.pentagon-ob Ob.Object.component Hm.Hom.algebra
      -- TODO: check vibe
      frameβ : (X : LU2C.ob HGpd) → Algebra.algebra X .fst ≡ actual X
      frameβ X = refl

    private
      -- TODO: check vibe
      flat-pasting : (X : LU2C.ob HGpd) → Fill (evalFrame (actual X))
      flat-pasting X = subst (λ frame → Fill (evalFrame frame)) (frameβ X) (Algebra.algebra X .snd)

    private
      -- TODO: check vibe
      hom-flat : (X : LU2C.ob HGpd) → Square (cong (λ η → N₀ η X) p) (cong (λ η → N₀ η X) q)
        (cong (λ η → N₀ η X) r) (cong (λ η → N₀ η X) s)
      hom-flat X =
        transport (λ i → Square
          (cong-embed (λ η → N₀ η X) src-pasting (~ i))
          (cong-embed (λ η → N₀ η X) tgt-pasting (~ i))
          (cong (λ η → N₀ η X) r) (cong (λ η → N₀ η X) s))
          (flat-pasting X)

    -- TODO: check vibe
    pentagon-hom : Square p q r s
    pentagon-hom = GpdEndoTrans□ {F = S} {G = T} {p = p} {q = q} {r = r} {s = s}
      (funExtSquare hom-flat)

-- TODO: check vibe
pentagon : ⊗pentagonₗ ≡ ⊗pentagonᵣ
pentagon = makeNatTransPath (funExt λ (F , G , H , K) → pentagon-ob F G H K)
  λ { {F , G , H , K} {F′ , G′ , H′ , K′} (α , β , γ , δ) →
    pentagon-hom {F = F} {F′} {G} {G′} {H} {H′} {K} {K′} α β γ δ }
-- END VIBE
