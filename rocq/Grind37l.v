(* ================================================================= *)
(* Phase 69 (tail): the TOP23 front (TOP69_TO_TOP23). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind36a Grind36ab Grind36h
               Grind37a Grind37h Grind37j.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

(* ----------------------------------------------------------------- *)
(* TOP69_TO_TOP23: the TOP22 state at (2j, 2) reaches TOP23 at     *)
(* the pair (2 * (j - 52629703877), 2).  The front is the Phase 68   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM68h (52629703874 = 52629703875 - 1, inherited from           *)
(* Grind36a.v), the hGRIND_even 26314851935 step rewrites the goal   *)
(* by NUM68a / NUM68b, and the TUP2_1 step rewrites via NUM68i' /  *)
(* NUM68b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S68h0 / S68g1 / S68g2 / S69a1,     *)
(* never by lia on the 52629M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP69_TO_TOP23 : forall j beta, 52629703878 <= j -> 2 <= beta ->
  hsteps (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 1 52629703875
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [20232815075; 10247151613; 2999815991; 1774085758; 269867176; 50857619; 31286212; 4825395; 735859; 399391; 20959; 10624; 211; 111; 35; 20; 0] 54204527085 1 105259407755
            ((2 * (j - 52629703877), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 52629703878; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 52629703877).
  { assert (E : 52629703877 = 52629703878 - 1)
      by (exact S69f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 52629703874 + 2 * (j - 52629703877)).
  { assert (E1 : 52629703877 = S (S (S 52629703874)))
      by (exact S69f2).
    assert (E2 : 52629703878 = S (S (S (S 52629703874))))
      by (exact S69f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834
    52629703874 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68h.
    apply (sTUP [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249834 52629703875 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S68h0 | lia]. }
  apply (hsteps_trans _ (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
    31124249833 1 52629703874 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68a. rewrite NUM68b.
    apply (hGRIND_even 26314851935 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
           31124249833 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S68g1 | exact S68g2]. }
  apply (hsteps_trans _ (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM68i'. rewrite NUM68b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 31124249833
           52629703873 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 52629703874
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
    0 3 2 (repeat (1, 2) 52629703874
     ++ ((2 * (j - 52629703877), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 52629703874 (2 * (j - 52629703877))
           [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S69a1 | lia]. }
  apply (CASCADE69 ((2 * (j - 52629703877), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP69_TO_TOP23.
