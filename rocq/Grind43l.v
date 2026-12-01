(* ================================================================= *)
(* Phase 75 (tail): the TOP29 front (TOP75_TO_TOP29). *)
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
               Grind42a Grind42ab Grind42h
               Grind43a Grind43h Grind43j.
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
(* TOP75_TO_TOP29: the TOP28 state at (2j, 2) reaches TOP29 at     *)
(* the pair (2 * (j - 4258174892345), 2).  The front is the Phase 74   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM74h (4258174892342 = 4258174892343 - 1, inherited from           *)
(* Grind40a.v), the hGRIND_even 2129087446169 step rewrites the goal   *)
(* by NUM74a / NUM74b, and the TUP2_1 step rewrites via NUM74i' /  *)
(* NUM74b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S74h0 / S74g1 / S74g2 / S75a1,     *)
(* never by lia on the 425817M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP75_TO_TOP29 : forall j beta, 4258174892346 <= j -> 2 <= beta ->
  hsteps (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 1 4258174892343
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 1 8516349784691
            ((2 * (j - 4258174892345), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 4258174892346; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 4258174892345).
  { assert (E : 4258174892345 = 4258174892346 - 1)
      by (exact S75f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 4258174892342 + 2 * (j - 4258174892345)).
  { assert (E1 : 4258174892345 = S (S (S 4258174892342)))
      by (exact S75f2).
    assert (E2 : 4258174892346 = S (S (S (S 4258174892342))))
      by (exact S75f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362
    4258174892342 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74h.
    apply (sTUP [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 4258174892343 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S74h0 | lia]. }
  apply (hsteps_trans _ (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
    2511496264361 1 4258174892342 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74a. rewrite NUM74b.
    apply (hGRIND_even 2129087446169 [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
           2511496264361 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S74g1 | exact S74g2]. }
  apply (hsteps_trans _ (HC [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM74i'. rewrite NUM74b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264361
           4258174892341 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 4258174892342
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
    0 3 2 (repeat (1, 2) 4258174892342
     ++ ((2 * (j - 4258174892345), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 4258174892342 (2 * (j - 4258174892345))
           [2511496264362; 365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S75a1 | lia]. }
  apply (CASCADE75 ((2 * (j - 4258174892345), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP75_TO_TOP29.
