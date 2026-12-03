(* ================================================================= *)
(* Phase 78 (tail): the TOP32 front (TOP78_TO_TOP32). *)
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
               Grind45a Grind45ab Grind45h
               Grind46a Grind46h Grind46j.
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
(* TOP78_TO_TOP32: the TOP31 state at (2j, 2) reaches TOP32 at     *)
(* the pair (2 * (j - 37374026350769), 2).  The front is the Phase 77   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM77h (37374026350766 = 37374026350767 - 1, inherited from           *)
(* Grind40a.v), the hGRIND_even 18687013175381 step rewrites the goal   *)
(* by NUM77a / NUM77b, and the TUP2_1 step rewrites via NUM77i' /  *)
(* NUM77b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S77h0 / S77g1 / S77g2 / S78a1,     *)
(* never by lia on the 3737402M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP78_TO_TOP32 : forall j beta, 37374026350770 <= j -> 2 <= beta ->
  hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 53051626465216 1 77683979725723
            ((2 * (j - 37374026350769), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 37374026350770; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 37374026350769).
  { assert (E : 37374026350769 = 37374026350770 - 1)
      by (exact S78f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 37374026350766 + 2 * (j - 37374026350769)).
  { assert (E1 : 37374026350769 = S (S (S 37374026350766)))
      by (exact S78f2).
    assert (E2 : 37374026350770 = S (S (S (S 37374026350766))))
      by (exact S78f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851
    37374026350766 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77h.
    apply (sTUP [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 37374026350767 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S77h0 | lia]. }
  apply (hsteps_trans _ (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    26452327195850 1 37374026350766 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77a. rewrite NUM77b.
    apply (hGRIND_even 18687013175381 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           26452327195850 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S77g1 | exact S77g2]. }
  apply (hsteps_trans _ (HC [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77i'. rewrite NUM77b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195850
           37374026350765 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350766
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
    0 3 2 (repeat (1, 2) 37374026350766
     ++ ((2 * (j - 37374026350769), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 37374026350766 (2 * (j - 37374026350769))
           [26452327195851; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S78a1 | lia]. }
  apply (CASCADE78 ((2 * (j - 37374026350769), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP78_TO_TOP32.
