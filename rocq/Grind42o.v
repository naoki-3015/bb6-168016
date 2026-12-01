(* ================================================================= *)
(* Phase 74 (tail): the r28 = 6 closing (TOP74_6). *)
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
               Grind42a Grind42ab Grind42h.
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

Lemma TOP74_6 : forall beta, 2 <= beta ->
  hsteps (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 1 4258174892343
            ((6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [4258174892343; 2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
            (beta + 4) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
    2511496264362 4258174892342 2
    ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74h.
    apply (sTUP [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 4258174892343
           6 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S74h0 | lia]. }
  apply (hsteps_trans _ (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
    2511496264361 1 4258174892342 ((2, 2) :: (4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74a. rewrite NUM74b.
    apply (hGRIND_even 2129087446169 [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
           2511496264361 ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S74g1 | exact S74g2]. }
  apply (hsteps_trans _ (HC [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342 1 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74i'. rewrite NUM74b.
    assert (E : ((4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264361
           4258174892341 4 ((1, 1) :: repeat (1, 2) (beta - 1)) 1); lia. }
  apply (hsteps_trans _ (HB [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342 1 4
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342
           ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HB [4258174892343; 2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 5 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74e'.
    apply (sTRANS2_1 [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
           4258174892342 3 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (beta + 4) with (5 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [4258174892343; 2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 5 beta); lia.
Qed.

Print Assumptions TOP74_6.
